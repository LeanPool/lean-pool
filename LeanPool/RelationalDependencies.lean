/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.RelationalDependencies.Armstrong
public import LeanPool.RelationalDependencies.Closure
public import LeanPool.RelationalDependencies.BoyceCodd
public import LeanPool.RelationalDependencies.Multivalued
public import LeanPool.RelationalDependencies.Basic
public import LeanPool.RelationalDependencies.FastCheck
public import LeanPool.RelationalDependencies.Approximate
public import LeanPool.RelationalDependencies.Example

/-!
# Functional and multivalued dependencies in relational databases

Source: doi:10.1145/509404.509414
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.RelationalDependencies.entails_iff_satisfies`,
  `LeanPool.RelationalDependencies.satisfies_of_entails`,
  `LeanPool.RelationalDependencies.derives_iff_sat`,
  `LeanPool.RelationalDependencies.satMulti_iff_lossless`,
  `LeanPool.RelationalDependencies.derives_iff_subset_attrClosure`,
  `LeanPool.RelationalDependencies.bcnf_of_mem_decompose`,
  `LeanPool.RelationalDependencies.lossless_decompose`,
  `LeanPool.RelationalDependencies.defect_isLeast`
Tags: relational-databases, functional-dependencies, multivalued-dependencies, normal-forms
MSC: 68P15, 03B70
-/

/-!
## Overview

* `LeanPool.RelationalDependencies.Armstrong`: relations as sets of tuples and soundness and
  completeness of the three-rule presentation for individual functional dependencies;
* `LeanPool.RelationalDependencies.Closure`: the attribute closure algorithm decides implication;
* `LeanPool.RelationalDependencies.BoyceCodd`: Boyce–Codd normal form and the lossless
  decomposition;
* `LeanPool.RelationalDependencies.Multivalued`: the theorems of Heath and Fagin, and soundness
  and completeness for the `Entails` presentation of the rules of Beeri, Fagin and Howard;
* `LeanPool.RelationalDependencies.Basic`: dependencies between two columns of a table, and the
  separate table they allow;
* `LeanPool.RelationalDependencies.FastCheck`: checking a dependency by sorting linearly ordered
  keys with decidable equality on values;
* `LeanPool.RelationalDependencies.Approximate`: the least number of rows to remove;
* `LeanPool.RelationalDependencies.Example`: a schema whose Boyce–Codd split loses a dependency.

Earlier formalizations: W. W. Armstrong, Y. Nakamura and P. Rudnicki, *Armstrong's Axioms*,
Journal of Formalized Mathematics 14 (2002), in Mizar; V. Benzaken, É. Contejean and S. Dumbrava,
*A Coq formalization of the relational data model*, ESOP 2014, doi:10.1007/978-3-642-54833-8_11;
S. Dumbrava's thesis (Université Paris-Saclay, 2016), in Coq, with inference rules for multivalued
dependencies; Heath's theorem in Lean in the repository hyperpolymath/lithoglyph.
-/
