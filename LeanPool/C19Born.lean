/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Memory
public import LeanPool.C19Born.Trials

/-!
# Exact spin fractions from discrete charge and face intensities

Source: url:https://github.com/gpartin/LeanBornRuleDerivation/tree/08d5120fe813f947bc132ff80fb23327c572aada
Authors: G. D. Partin
Status: verified
Main declarations: `C19Born.Angles.unique_split`, `C19Born.Angles.weights_from_action`,
  `C19Born.Live.all_steps`, `C19Born.Optics.combined`, `C19Born.Memory.symmetry_iff`,
  `C19Born.Memory.two_contacts`, `C19Born.Memory.equal_weights_no_wins`, `C19Born.no_universal_half`
Tags: mathematical-physics, polarization, spin
MSC: 81P15, 81R05
-/

/-
Upstream MIT notice for the Born and Pauli sources

MIT License

Copyright (c) 2026 G. D. Partin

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
