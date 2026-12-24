/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.KPZDirectedLandscape.Airy.MqrScale.ZeroWedgeScale
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Roots.IsDLLawIffEqDovFieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.Geodesics.Main
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetExistsUniqueAndCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetMetricComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.DirectedLandscapeExistsUnique

/-!
# The directed landscape and the KPZ fixed point

Source: arxiv:1812.00309v7, url:https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/8161c07f773f84cf28ac802f5cd94ade7542357f
Authors: Scott Armstrong, Christopher Janjigian
Status: verified
Main declarations: `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw`,
  `KPZIdentification.Geodesics.ae_exists_unique_geodesic`,
  `PathLaws.DL.Draft.airySheet_exists_unique_and_coupling`,
  `PathLaws.DL.Draft.airySheet_metricComposition`,
  `PathLaws.DL.Draft.directedLandscape_exists_unique`,
  `KPZDirectedLandscape.KPZFixedPoint.tendsto_packedCdf_mqrCdf`,
  `KPZDirectedLandscape.Airy.mqrCdf_zeroWedge_eq_tracyWidomGUE`
Tags: directed-landscape, kpz-fixed-point, last-passage-percolation, airy-sheet, tracy-widom
MSC: 60K35, 60G60, 82C22
-/
