/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19JeansInstability.Witness
public import LeanPool.C19JeansInstability.ResolvedLimit

/-!
# Density instability and the cold-wave Jeans cutoff on a cubic lattice

Source: url:https://github.com/gpartin/LeanJeansDerivation
Authors: G. D. Partin
Status: verified
Main declarations: `C19Jeans.native_jeans_pair`, `C19Jeans.unstable_below_unique_cutoff`,
  `C19Jeans.resolved_occupied_roots_close`, `C19Jeans.standard_wave_form`
Tags: mathematical-physics, continuum-limit, difference-equations, spectral-theory
MSC: 37M05, 39A30, 35Q55
-/
