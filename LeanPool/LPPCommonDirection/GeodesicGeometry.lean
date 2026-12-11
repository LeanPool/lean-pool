/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.OneSidedSupportTilt
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionSupportFaces
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SignedCocyclePath
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsSemiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsBiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.Ancestors
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalFutureVariables

/-!
# Definitions for directed geodesic geometry

This module collects the definitions of signed cocycle paths, directed geodesics and their
ancestors. These objects describe the geodesic geometry in Theorem A.4 of arXiv:1908.09040v3.
-/
