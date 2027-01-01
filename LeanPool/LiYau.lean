/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.LiYau.AcrossSpaces
public import LeanPool.LiYau.Book.Family
public import LeanPool.LiYau.Compact.Cylinder
public import LeanPool.LiYau.Form.KernelExistence
public import LeanPool.LiYau.Form.Score
public import LeanPool.LiYau.Graph.Estimate
public import LeanPool.LiYau.KernelGradientVersion
public import LeanPool.LiYau.Lie.Characterization
public import LeanPool.LiYau.MainTheorems
public import LeanPool.LiYau.OU.Counterexample
public import LeanPool.LiYau.ThreePageTest
public import LeanPool.LiYau.Tree.Ahlfors
public import LeanPool.LiYau.Vector.Grushin
public import LeanPool.LiYau.Vector.Martinet
public import LeanPool.LiYau.Vector.OpenHormander
public import LeanPool.LiYau.Weight.Corollary

/-!
# Li–Yau inequalities on Dirichlet spaces

Source: arxiv:2612.09973, doi:10.5281/zenodo.25274134, url:https://github.com/fbaudoin/li-yau-lean/tree/e780995c60101e9290ed83f9fd6253e7fdc8e753
Authors: Fabrice Baudoin
Status: verified
Main declarations: `LiYau.Main.A_gaussian`, `LiYau.Main.B_semigroup_with_domain`, `LiYau.Main.C`,
  `LiYau.Main.D`, `LiYau.Main.CD_family`, `LiYau.Main.E`, `LiYau.Main.E_carnot`
Tags: Dirichlet forms, heat kernels, Li–Yau inequalities, Lie groups
MSC: 35K08, 31C25, 58J35
-/
