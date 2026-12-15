/-
Copyright (c) 2026 École polytechnique fédérale de Lausanne (EPFL). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Serhat Emre Coban
-/

module

public import LeanPool.LeanInfoTheory.InformationMeasures
public import LeanPool.LeanInfoTheory.Probability.NeymanPearson
public import LeanPool.LeanInfoTheory.Probability.TotalVariationTopology
public import LeanPool.LeanInfoTheory.Shannon.Continuity
public import LeanPool.LeanInfoTheory.Shannon.PrefixCodeLengthIid
public import LeanPool.LeanInfoTheory.Shannon.SemanticBridge
public import LeanPool.LeanInfoTheory.Shannon.SourceChannelConverse
public import LeanPool.LeanInfoTheory.Shannon.SourceChannelSeparation
public import LeanPool.LeanInfoTheory.Shannon.StandardChannelCapacity
public import LeanPool.LeanInfoTheory.Shannon.TypeClassProbability

/-!
# Complete finite Shannon information-theory import

This import-only umbrella gathers LeanInfoTheory's complete supported
mathematical stack. It combines finite-channel, entropy-bound, Fano, finite-family, semantic,
KL, Markov, gluing, sufficiency, convexity, total-variation, coupling, finite-simplex
topology, finite dependent products, Fin block transports and iid laws, finite
product-channel rows and restrictions, TV
convergence, quantitative entropy
continuity, qualitative information continuity, and unit-conversion modules.

The information-density module supplies the signed input-output log ratio in nats
and support inclusion for the joint and independent-pair laws.

The prefix-code module gives the binary Kraft inequality over the original
source labels, including a singleton assigned the empty word.
The least expected length of an iid block code, divided by its positive
block length `n`, lies between the source entropy in bits and that entropy
plus `1/n`, with a strict upper bound.

The word-type module counts the positions occupied by each symbol and
enumerates all natural count vectors totaling the word length.
At positive length, the empirical-law module normalizes these counts and
identifies the support with the symbols that occur.

For each target above entropy, the focused asymptotic source-coding owner supplies
one finite-iid code family with vanishing error and an eventual rate bound.
Finite-channel information capacity is an attained supremum in nats, with a
universal objective bound and input/output alphabet bounds. Product capacity is
the sum of coordinate capacities, with an arbitrary-input memoryless nC bound.
The focused standard-channel owner gives noiseless, input-independent, binary
symmetric and binary erasure capacities, with actual uniform attaining inputs.
BSC exposes its uniform witness directly; BEC supplies its all-input entropy formula.
The four standard capacity values also have explicit scalar bits equations
through the existing Units conversion.

The focused channel-code owner defines deterministic block codes, their actual
uniform-message sampling laws and average decoding error, including collisions,
singleton budgets and zero/one blocklengths.

The finite channel-coding owner connects those actual laws to Markov data
processing, the Fano-capacity bound and its positive-length rate/error forms.

The channel-coding asymptotic owner derives eventual rate boundedness from
vanishing average error, then proves every positive-tolerance capacity cap and
the real limsup bound for the same arbitrary code family.

An eventual rate above capacity gives a quantitative eventual error bound and
a positive error floor. A fixed positive rate gap occurring infinitely often
rules out vanishing error, including for unbounded rate sequences.

It deliberately excludes `LeanInfoTheory.Basic`, `LeanInfoTheory.Examples`, and
`LeanInfoTheory.MathlibFragments`, which are non-stable development, regression,
and reference anchors rather than public mathematical API.
-/
