/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/

module

public import LeanPool.MandelbrotLocalConnectivity.LocalConnectivity

/-!
# Local connectivity of the Mandelbrot set

Source: url:https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296
Authors: Kaarel Kurik
Status: verified
Main declarations: `MLC.mandelbrot_locallyConnected`, `MLC.mandelbrot_locallyConnected_metric`
Tags: mandelbrot-set, complex-dynamics, local-connectivity, renormalization, quasiconformal-maps
MSC: 37F46, 37F25, 37F31, 30C62
-/

/-!
## Source references

The formalization follows Manvir Jaswal's papers, with a different rigidity argument in the
bounded-denominator case. The citation keys in the Lean files refer to these papers.

* [Jas26a: The size of primitive copies of the Mandelbrot set and local connectivity](https://doi.org/10.5281/zenodo.25506930)
* [Jas26b: Local connectivity of the Mandelbrot set at satellite parameters with unbounded denominators](https://doi.org/10.5281/zenodo.25506943)
* [Jas26d: Nearly neutral cycles of unicritical polynomials](https://doi.org/10.5281/zenodo.25506946)

The [upstream section-to-file map](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/PLAN.md)
lists the main modules for each paper section. References beginning with `notes-review/`
identify files in the [upstream proof notes](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/notes-review)
at the imported commit.
-/
