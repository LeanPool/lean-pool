/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.GeneralizedRiemannHypothesis.Main

/-!
# The Riemann hypothesis and GRH for Dirichlet L-functions

Source: url:https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
Status: verified
Main declarations: `GRH.riemannHypothesis`, `GRH.riemannZeta_eq_zero_re`,
  `GRH.LFunction_ne_zero_of_half_lt_re`, `GRH.LFunction_eq_zero_re`,
  `GRH.LFunction_eq_zero_re_of_isPrimitive`
Tags: number-theory, riemann-hypothesis, dirichlet-l-functions, automorphic-forms
MSC: 11M26, 11M20, 11F27
-/

/-!
## Upstream attribution

The proof is due to Levent Alpöge with Claude. This port is based on the compact edition
released by Luke Sernau and colleagues at Anthropic, copyright (c) 2026 Anthropic, PBC,
under the Apache License, Version 2.0. The port adapts module paths, namespaces, imports
and proofs for Lean Pool. Some declarations adapt Mathlib definitions or proofs, under
the same license. The corresponding notices appear in the relevant files.

The original public mathematical announcement is at
<https://alpo.ge/remark.pdf>.

### Mathlib notices

The upstream compact edition credits the following Mathlib files for adapted portions.

- `Mathlib/Algebra/Algebra/Defs.lean`. Copyright (c) 2018 Kenny Lau. All rights reserved. Authors:
  Kenny Lau, Yury Kudryashov

- `Mathlib/Algebra/Algebra/RestrictScalars.lean`. Copyright (c) 2018 Kenny Lau. All rights reserved.
  Authors: Kenny Lau, Yury Kudryashov

- `Mathlib/Algebra/Group/Submonoid/Operations.lean`. Copyright (c) 2018 Johannes Hölzl. All rights
  reserved. Authors: Johannes Hölzl, Kenny Lau, Johan Commelin, Mario Carneiro, Kevin Buzzard,
  Amelia Livingston, Yury Kudryashov

- `Mathlib/Algebra/Homology/CommSq.lean`. Copyright (c) 2024 Joël Riou. All rights reserved.
  Authors: Joël Riou

- `Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughInjectives.lean`. Copyright (c) 2025 Joël
  Riou. All rights reserved. Authors: Joël Riou

- `Mathlib/Algebra/Homology/DerivedCategory/Ext/MapBijective.lean`. Copyright (c) 2025 Nailin Guan.
  All rights reserved. Authors: Nailin Guan

- `Mathlib/Algebra/Module/ZLattice/Basic.lean`. Copyright (c) 2023 Xavier Roblot. All rights
  reserved. Authors: Xavier Roblot

- `Mathlib/Algebra/Module/ZLattice/Covolume.lean`. Copyright (c) 2024 Xavier Roblot. All rights
  reserved. Authors: Xavier Roblot

- `Mathlib/AlgebraicGeometry/Morphisms/Flat.lean`. Copyright (c) 2024 Christian Merten. All rights
  reserved. Authors: Christian Merten, Andrew Yang

- `Mathlib/AlgebraicGeometry/Morphisms/QuasiCompact.lean`. Copyright (c) 2022 Andrew Yang. All
  rights reserved. Authors: Andrew Yang

- `Mathlib/AlgebraicGeometry/Morphisms/Separated.lean`. Copyright (c) 2024 Christian Merten. All
  rights reserved. Authors: Christian Merten, Andrew Yang

- `Mathlib/AlgebraicGeometry/Morphisms/SmoothFiber.lean`. Copyright (c) 2026 Christian Merten. All
  rights reserved. Authors: Christian Merten

- `Mathlib/AlgebraicGeometry/PointsPi.lean`. Copyright (c) 2024 Andrew Yang. All rights reserved.
  Authors: Andrew Yang

- `Mathlib/AlgebraicGeometry/ValuativeCriterion.lean`. Copyright (c) 2024 Andrew Yang, Qi Ge,
  Christian Merten. All rights reserved. Authors: Andrew Yang, Qi Ge, Christian Merten

- `Mathlib/Analysis/Calculus/LogDeriv.lean`. Copyright (c) 2024 Chris Birkbeck. All rights reserved.
  Authors: Chris Birkbeck

- `Mathlib/Analysis/Complex/Circle.lean`. Copyright (c) 2021 Heather Macbeth. All rights reserved.
  Authors: Heather Macbeth

- `Mathlib/Analysis/Fourier/AddCircleMulti.lean`. Copyright (c) 2023 David Loeffler. All rights
  reserved. Authors: David Loeffler

- `Mathlib/Analysis/Matrix/LDL.lean`. Copyright (c) 2022 Alexander Bentkamp. All rights reserved.
  Authors: Alexander Bentkamp

- `Mathlib/Analysis/Matrix/Order.lean`. Copyright (c) 2025 Monica Omar. All rights reserved.
  Authors: Monica Omar

- `Mathlib/Analysis/Normed/Module/FiniteDimension.lean`. Copyright (c) 2019 Sébastien Gouëzel. All
  rights reserved. Authors: Sébastien Gouëzel

- `Mathlib/CategoryTheory/Monoidal/Cartesian/CommGrp_.lean`. Copyright (c) 2025 Yaël Dillies. All
  rights reserved. Authors: Yaël Dillies

- `Mathlib/CategoryTheory/Monoidal/CommMon_.lean`. Copyright (c) 2020 Kim Morrison. All rights
  reserved. Authors: Kim Morrison

- `Mathlib/CategoryTheory/Yoneda.lean`. Copyright (c) 2017 Kim Morrison. All rights reserved.
  Authors: Kim Morrison

- `Mathlib/Data/Matrix/Block.lean`. Copyright (c) 2018 Ellen Arlt. All rights reserved. Authors:
  Ellen Arlt, Blair Shi, Sean Leather, Mario Carneiro, Johan Commelin

- `Mathlib/Data/Matrix/Composition.lean`. Copyright (c) 2024 Yunzhou Xie. All rights reserved.
  Authors: Kevin Buzzard, Yunzhou Xie, Eric Wieser

- `Mathlib/FieldTheory/Galois/IsGaloisGroup.lean`. Copyright (c) 2025 Thomas Browning. All rights
  reserved. Authors: Thomas Browning

- `Mathlib/FieldTheory/IsAlgClosed/Classification.lean`. Copyright (c) 2022 Chris Hughes. All rights
  reserved. Authors: Chris Hughes

- `Mathlib/Geometry/Manifold/BumpFunction.lean`. Copyright (c) 2021 Yury Kudryashov. All rights
  reserved. Authors: Yury Kudryashov

- `Mathlib/Geometry/Manifold/PartitionOfUnity.lean`. Copyright (c) 2021 Yury Kudryashov. All rights
  reserved. Authors: Yury Kudryashov

- `Mathlib/GroupTheory/Index.lean`. Copyright (c) 2021 Thomas Browning. All rights reserved.
  Authors: Thomas Browning

- `Mathlib/LinearAlgebra/Determinant.lean`. Copyright (c) 2019 Johannes Hölzl. All rights reserved.
  Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen

- `Mathlib/LinearAlgebra/ExteriorAlgebra/Basic.lean`. Copyright (c) 2020 Adam Topaz. All rights
  reserved. Authors: Zhangir Azerbayev, Adam Topaz, Eric Wieser

- `Mathlib/LinearAlgebra/FreeModule/Finite/Quotient.lean`. Copyright (c) 2025 Xavier Roblot. All
  rights reserved. Authors: Anne Baanen, Xavier Roblot

- `Mathlib/LinearAlgebra/Matrix/Adjugate.lean`. Copyright (c) 2019 Anne Baanen. All rights reserved.
  Authors: Anne Baanen

- `Mathlib/LinearAlgebra/Matrix/Block.lean`. Copyright (c) 2019 Johannes Hölzl. All rights reserved.
  Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen, Wen Yang

- `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`. Copyright (c) 2020 Kim Morrison. All rights
  reserved. Authors: Kim Morrison

- `Mathlib/LinearAlgebra/Matrix/Charpoly/Univ.lean`. Copyright (c) 2024 Johan Commelin. All rights
  reserved. Authors: Johan Commelin

- `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`. Copyright (c) 2018 Kenny Lau. All rights
  reserved. Authors: Kenny Lau, Chris Hughes, Anne Baanen

- `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean`. Copyright (c) 2021 Chris Birkbeck.
  All rights reserved. Authors: Chris Birkbeck

- `Mathlib/LinearAlgebra/Matrix/Kronecker.lean`. Copyright (c) 2021 Filippo A. E. Nuccio. All rights
  reserved. Authors: Filippo A. E. Nuccio, Eric Wieser

- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`. Copyright (c) 2022 Alexander Bentkamp. All
  rights reserved. Authors: Alexander Bentkamp, Eric Wieser, Jeremy Avigad, Johan Commelin

- `Mathlib/LinearAlgebra/PiTensorProduct/Generators.lean`. Copyright (c) 2026 Joël Riou. All rights
  reserved. Authors: Joël Riou

- `Mathlib/LinearAlgebra/Trace.lean`. Copyright (c) 2019 Johannes Hölzl. All rights reserved.
  Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen, Antoine Labelle

- `Mathlib/LinearAlgebra/Vandermonde.lean`. Copyright (c) 2020 Anne Baanen. All rights reserved.
  Authors: Anne Baanen, Peter Nelson

- `Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`. Copyright (c) 2023 Yury Kudryashov. All
  rights reserved. Authors: Yury Kudryashov

- `Mathlib/MeasureTheory/Constructions/Pi.lean`. Copyright (c) 2020 Floris van Doorn. All rights
  reserved. Authors: Floris van Doorn

- `Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.lean`. Copyright (c) 2021 Sébastien
  Gouëzel. All rights reserved. Authors: Sébastien Gouëzel

- `Mathlib/MeasureTheory/Group/Prod.lean`. Copyright (c) 2021 Floris van Doorn. All rights reserved.
  Authors: Floris van Doorn

- `Mathlib/MeasureTheory/Integral/Bochner/Set.lean`. Copyright (c) 2020 Zhouhang Zhou. All rights
  reserved. Authors: Zhouhang Zhou, Yury Kudryashov

- `Mathlib/MeasureTheory/Integral/Pi.lean`. Copyright (c) 2023 Xavier Roblot. All rights reserved.
  Authors: Xavier Roblot

- `Mathlib/NumberTheory/Cyclotomic/PrimitiveRoots.lean`. Copyright (c) 2022 Riccardo Brasca. All
  rights reserved. Authors: Alex J. Best, Riccardo Brasca, Eric Rodriguez

- `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`. Copyright (c) 2024 David Loeffler. All
  rights reserved. Authors: David Loeffler, Michael Stoll

- `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean`. Copyright (c) 2022 Michael Stoll. All
  rights reserved. Authors: Michael Stoll

- `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean`. Copyright (c) 2026 Chris
  Birkbeck. All rights reserved. Authors: Chris Birkbeck

- `Mathlib/NumberTheory/ModularForms/QExpansion.lean`. Copyright (c) 2024 David Loeffler. All rights
  reserved. Authors: David Loeffler

- `Mathlib/NumberTheory/NumberField/CMField.lean`. Copyright (c) 2025 X. Roblot. All rights
  reserved. Authors: Xavier Roblot

- `Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean`. Copyright (c) 2025 Xavier Roblot. All
  rights reserved. Authors: Xavier Roblot

- `Mathlib/NumberTheory/NumberField/Discriminant/Different.lean`. Copyright (c) 2025 Andrew Yang.
  All rights reserved. Authors: Andrew Yang

- `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean`. Copyright (c) 2022 Xavier Roblot. All
  rights reserved. Authors: Xavier Roblot

- `Mathlib/NumberTheory/Padics/Complex.lean`. Copyright (c) 2025 María Inés de Frutos-Fernández. All
  rights reserved. Authors: María Inés de Frutos-Fernández

- `Mathlib/NumberTheory/Padics/PadicNumbers.lean`. Copyright (c) 2018 Robert Y. Lewis. All rights
  reserved. Authors: Robert Y. Lewis

- `Mathlib/NumberTheory/PrimesCongruentOne.lean`. Copyright (c) 2020 Riccardo Brasca. All rights
  reserved. Authors: Riccardo Brasca

- `Mathlib/NumberTheory/RamificationInertia/Basic.lean`. Copyright (c) 2022 Anne Baanen. All rights
  reserved. Authors: Anne Baanen

- `Mathlib/NumberTheory/RamificationInertia/Galois.lean`. Copyright (c) 2024 Yongle Hu. All rights
  reserved. Authors: Yongle Hu, Jiedong Jiang

- `Mathlib/Order/Extension/Well.lean`. Copyright (c) 2022 Yaël Dillies, Junyan Xu. All rights
  reserved. Authors: Yaël Dillies, Junyan Xu

- `Mathlib/RepresentationTheory/Invariants.lean`. Copyright (c) 2022 Antoine Labelle. All rights
  reserved. Authors: Antoine Labelle

- `Mathlib/RingTheory/DedekindDomain/Different.lean`. Copyright (c) 2023 Andrew Yang. All rights
  reserved. Authors: Andrew Yang

- `Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean`. Copyright (c) 2025 Andrew Yang. All rights
  reserved. Authors: Wanyi He, Jiedong Jiang, Christian Merten, Jingting Wang, Andrew Yang, Shouxin
  Zhang

- `Mathlib/RingTheory/Jacobson/Ring.lean`. Copyright (c) 2020 Devon Tuma. All rights reserved.
  Authors: Devon Tuma

- `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`. Copyright (c) 2020 Johan Commelin. All rights
  reserved. Authors: Johan Commelin, Eric Wieser

- `Mathlib/RingTheory/Nullstellensatz.lean`. Copyright (c) 2021 Devon Tuma. All rights reserved.
  Authors: Devon Tuma

- `Mathlib/RingTheory/Perfection.lean`. Copyright (c) 2020 Kenny Lau. All rights reserved. Authors:
  Kenny Lau

- `Mathlib/RingTheory/Perfectoid/BDeRham.lean`. Copyright (c) 2025 Jiedong Jiang. All rights
  reserved. Authors: Jiedong Jiang

- `Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean`. Copyright (c) 2025 Andrew Yang.
  All rights reserved. Authors: Andrew Yang

- `Mathlib/RingTheory/PowerSeries/Derivative.lean`. Copyright (c) 2023 Richard M. Hill. All rights
  reserved. Authors: Richard M. Hill, Ralf Stephan

- `Mathlib/RingTheory/RamificationInertia/Basic.lean`. Copyright (c) 2026 Thomas Browning. All
  rights reserved. Authors: Thomas Browning

- `Mathlib/RingTheory/Regular/IsSMulRegular.lean`. Copyright (c) 2024 Brendan Murphy. All rights
  reserved. Authors: Brendan Murphy

- `Mathlib/RingTheory/Smooth/NoetherianDescent.lean`. Copyright (c) 2024 Christian Merten. All
  rights reserved. Authors: Judith Ludwig, Christian Merten

- `Mathlib/RingTheory/Unramified/Dedekind.lean`. Copyright (c) 2026 Thomas Browning. All rights
  reserved. Authors: Thomas Browning

- `Mathlib/RingTheory/Valuation/LocalSubring.lean`. Copyright (c) 2024 Andrew Yang, Yaël Dillies,
  Javier López-Contreras, Daniel Funck, Junyan Xu. All rights reserved. Authors: Andrew Yang, Yaël
  Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu

- `Mathlib/RingTheory/WittVector/IsPoly.lean`. Copyright (c) 2020 Johan Commelin. All rights
  reserved. Authors: Johan Commelin, Robert Y. Lewis

- `Mathlib/RingTheory/WittVector/TeichmullerSeries.lean`. Copyright (c) 2025 Jiedong Jiang. All
  rights reserved. Authors: Jiedong Jiang

- `Mathlib/Topology/Algebra/ClopenNhdofOne.lean`. Copyright (c) 2024 Nailin Guan. All rights
  reserved. Authors: Nailin Guan, Yi Song, Xuchun Li, Bryan Wang

- `Mathlib/Topology/Algebra/Valued/WithZeroMulInt.lean`. Copyright (c) 2025 Salvatore Mercuri. All
  rights reserved. Authors: Salvatore Mercuri

- `Mathlib/Topology/DenseEmbedding.lean`. Copyright (c) 2019 Reid Barton. All rights reserved.
  Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot

- `Mathlib/Topology/Maps/Proper/Basic.lean`. Copyright (c) 2023 Anatole Dedecker. All rights
  reserved. Authors: Anatole Dedecker, Etienne Marion
-/
