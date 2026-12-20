/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import LeanPool.AtiyahSinger.Analysis.EvenDimensionalTwistedSpinIndex
public import LeanPool.AtiyahSinger.Analysis.FullSymbolCohomologicalIndexTheorem
public import LeanPool.AtiyahSinger.Topology.SupportedNormalThomCharacter

/-!
# The Atiyah–Singer index theorem

Source: doi:10.1515/9781400883912, url:https://github.com/alpha-squared-labs/Lean-Atiyah-Singer/tree/687bb244144ef6153199ae953fc63610221267e4
Authors: Alpha Squared Labs
Status: verified
Main declarations: `AtiyahSinger.supportedIntegral_normalChernCharacter_supportedThom`,
  `AtiyahSinger.supportedIntegral_chernCharacter_of_compactification`,
  `AtiyahSinger.compactSupportCohomologyToOnePoint_normal_bijective`,
  `AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_cotangentTopologicalIndex_fullSymbol`,
  `AtiyahSinger.PseudodifferentialOperator.index_eq_cotangentTopologicalIndex_fullSymbol`,
  `AtiyahSinger.DifferentialOperator.index_eq_cotangentTopologicalIndex`,
  `AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_tangent_characteristic_number_fullSymbol`,
  `AtiyahSinger.PseudodifferentialOperator.index_eq_tangent_characteristic_number_fullSymbol`,
  `AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number_fullSymbol`,
  `AtiyahSinger.PseudodifferentialOperator.index_eq_base_characteristic_number_fullSymbol`,
  `AtiyahSinger.EvenDimensionalSpinInput.twistedDiracPlus_index`
Tags: characteristic-classes, compact-support, k-theory, vector-bundles, index-theory, spin-geometry
MSC: 19L10, 55N15, 57R20, 58J20, 58J05
-/
