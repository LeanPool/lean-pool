/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

module

public import LeanPool.ElboimSly.Frozen.Theorems.ExistsUniqueTrajectories
public import LeanPool.ElboimSly.Frozen.Theorems.IndMain
public import LeanPool.ElboimSly.Frozen.Theorems.InterchangePiBijective
public import LeanPool.ElboimSly.Frozen.Theorems.PoissonKmtCoupling
public import LeanPool.ElboimSly.Frozen.Theorems.RootR1
public import LeanPool.ElboimSly.Frozen.Theorems.RootR2
public import LeanPool.ElboimSly.Frozen.Theorems.X1ThetaCoupling

/-!
# Infinite cycles in the interchange process in five dimensions

Source: arxiv:2211.17023v3, url:https://github.com/scottnarmstrong/elboim-sly/tree/3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46
Authors: Scott Armstrong, Ahmed Bou-Rabee
Status: verified
Main declarations: `ElboimSly.root_R2`, `ElboimSly.root_R1`, `ElboimSly.ind_main`,
  `ElboimSly.existsUnique_trajectories`, `ElboimSly.interchangePi_bijective`,
  `ElboimSly.poisson_kmt_coupling`, `ElboimSly.x1theta_coupling`
Tags: probability, interacting-particle-systems, random-permutations, brownian-motion
MSC: 60K35, 82B20, 60G50, 60J65
-/
