/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

public import LeanPool.TseitinPCRSpace.Solution

/-!
# Monomial space lower bounds for Tseitin refutations

Source: doi:10.5281/zenodo.24968873, url:https://github.com/ObuchiYuki/tseitin-pcr-linear-space/blob/da5b2f63754429def3a083642b3d99f80b6da724/PROOF.md
Authors: Yuki Obuchi
Status: verified
Main declarations: `TseitinPCRSpace.Solution.terminal_separation`,
  `TseitinPCRSpace.Solution.bridgeless`, `TseitinPCRSpace.Solution.three_edge_connected_strong`
Tags: proof complexity, polynomial calculus, Tseitin formulas, graph expansion
MSC: 03F20, 68Q17, 05C50
-/

/-
Upstream license for the imported Lean sources.

MIT License

Copyright (c) 2026 Yuki Obuchi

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

-- Modified for Lean Pool.
