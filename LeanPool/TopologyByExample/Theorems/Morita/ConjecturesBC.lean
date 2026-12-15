/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Prop1
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Assembly
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Choice
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.MainLemma

/-!
# Morita's conjectures M(b) and M(c)

Morita's conjecture M(b) (catalogue problem TBE-OP-0042) says that a normal `T₁` space `X` is
metrizable if `X × Y` is normal for every normal `T₁` space `Y` whose products with all
metrizable spaces are normal; by Morita's characterization these `Y` are the normal P-spaces.
His conjecture M(c) (TBE-OP-0066) says that `X` is metrizable and a countable union of closed
locally compact subspaces if `X × Y` is normal for every normal `T₁` countably paracompact
space `Y`. Both are proved here, in ZFC.

The proof of M(b) follows two papers.

* K. Chiba, T. C. Przymusiński and M. E. Rudin, "Normality of product spaces and Morita's
  conjectures", Topology Appl. 22 (1986) 19–32. Their Proposition 1 (with a modified Bing space)
  shows that a non-metrizable space of the hypothesis class has an increasing `ω₁`-sequence of
  sets `A α` and a point in the closure of their union but in the closure of no `A α`; their
  Lemma 3 shows that such a space `X` has non-normal product with any space carrying an
  increasing open `ω₁`-cover with no refinement by at most `κ` closed sets, for `κ ≥ #X`. They
  used these, with a space constructed under `V = L`, to prove M(b) (their "Morita's conjecture
  I") under `V = L`.
* Z. Balogh, "Nonshrinking open covers and K. Morita's duality conjectures", Topology Appl. 115
  (2001) 333–341. His Theorem 1 constructs, in ZFC and for every uncountable `κ`, a normal `T₁`
  Morita P-space with such a cover; he notes that with the work of Chiba, Przymusiński and Rudin
  this proves Morita's conjectures.

Given a non-metrizable `X` in the hypothesis class, Balogh's space for `κ = max #X ℵ₁` is a test
space, so its product with `X` is normal, contradicting Lemma 3. M(c) then follows from the
implication M(b) ⇒ M(c) of `TopologyByExample.OpenProblems.Solutions.Morita.BImpliesC`, due to
Morita and formalized earlier by our own reconstruction.

Several cited results are proved by our own arguments:

* Morita's theorem that the product of a normal P-space with a metrizable space is normal
  (K. Morita, Math. Ann. 154 (1964) 365–382; we have not read that paper), in `MoritaP`;
* that members of the hypothesis class are paracompact (one direction of Tamano's theorem, using
  `X × βX`, in `Paracompact`) and perfectly normal (via Bing's Example H, in `PerfectlyNormal`);
* that the product of a perfectly normal space with a metrizable space is perfectly normal
  (`PerfectlyNormalProd`), and the perfect normality of the modified Bing space, which
  Chiba, Przymusiński and Rudin state without proof (`ChibaPrzymusinskiRudin.BingSpace`);
* the Δ-system lemma at a regular uncountable cardinal (`LemmaG`) and the cardinal and `ω₁`
  facts used in Balogh's construction.

In Balogh's argument we use explicit `κ`-closure sets (`Balogh.KappaClosure`, `Balogh.Models`)
in place of elementary submodels. In Lemma 3 we require the cover to be continuous at limit
stages, as Balogh's cover is. None of this is claimed as new, and it has not been checked by a
human.

## Map of the files

* Following Chiba, Przymusiński and Rudin: the files under `ChibaPrzymusinskiRudin/`
  (`BingSpace`, `Prop1Facts`, `Prop1FactsFour`, `Prop1FactsClaim`, `Prop1BaseDefs`,
  `Prop1Base`, `Prop1`, `Lemma3`, `Assembly`).
* Supporting results: `Defs`, `MoritaP`, `Paracompact`, `PerfectlyNormalProd`,
  `PerfectlyNormal`, `BingH`, `LemmaG`, `Pairs`, `Compact`.
* Following Balogh: the files under `Balogh/`.
* The implication M(b) ⇒ M(c): `Reduction`, `BImpliesC`, `MichaelType`, `Hurewicz`,
  `HurewiczBasic`, `HurewiczScheme`.

## Main results

* `TopologyByExample.Morita.baloghSpaces`: Balogh's spaces exist.
* `TopologyByExample.Morita.moritaConjectureB`: M(b).
* `TopologyByExample.Morita.moritaConjectureC`: M(c).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.Morita

open Balogh

/-- **Balogh.** For every `κ ≥ ℵ₁` there is a normal `T₁` Morita P-space with an increasing
open `ω₁`-cover, continuous at limits, with no refinement by at most `κ` closed sets. -/
theorem baloghSpaces : BaloghSpaces :=
  baloghSpaces_of (fun _ hκ ξs hξ => exists_nbhdSystem hκ ξs hξ) (fun _ hκ => mainLemma hκ)

/-- **Morita's conjecture M(b)** (Chiba–Przymusiński–Rudin and Balogh). -/
theorem moritaConjectureB : OpenProblems.SetTheoreticFlagship.MoritaConjectureB :=
  moritaConjectureB_of_baloghSpaces baloghSpaces

/-- **Morita's conjecture M(c)**, from M(b) by Morita's implication. -/
theorem moritaConjectureC : OpenProblems.SetTheoreticFlagship.MoritaConjectureC :=
  moritaConjectureC_of_baloghSpaces baloghSpaces

end TopologyByExample.Morita
