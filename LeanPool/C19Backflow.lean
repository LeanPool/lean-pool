/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Backflow.WeightedIntensity

/-!
# Quantum backflow at periodic cubic-lattice ticks

Source: url:https://github.com/gpartin/LeanBackflowDerivation/tree/225819fe5fc9dd135dbb5fd5e8354d73c33a2ad9
Authors: G. D. Partin
Status: verified
Main declarations: `Backflow.full_action_derivative`, `Backflow.plane_flux_is_action_flux`,
  `Backflow.compact_interval_backflow`, `Backflow.weighted_regional_readout_error`,
  `Backflow.weighted_both_effects`
Tags: mathematical-physics, quantum-dynamics, quantum-backflow, cubic-lattice
MSC: 81Q05, 39A14
-/

/-! ## Scope of the native derivative and regional readout

The native action derivative assumes `StableBand h`. The weighted regional
readout error assumes `StableBand h` and `0 ≤ w ≤ 1`; the fixed-step backflow
and open-weight-interval certificates retain their stated scope.
-/

/-! ## Upstream MIT notice

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
