/-
Copyright (c) 2026 Takuya Nemoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Takuya Nemoto
-/
module

public import LeanPool.SignedGraphBalance.Basic
public import LeanPool.SignedGraphBalance.CycleBalance

/-!
# Structural balance of signed graphs

Source: doi:10.1307/mmj/1028989917, url:https://github.com/cpsbvbng26-dotcom/lean-all-papers/tree/078b8df12a93d07c38c15a04c83d1de4e530a8d8
Authors: Takuya Nemoto
Status: verified
Main declarations: `SignedGraphBalance.balancedIffPartition`,
  `SignedGraphBalance.simpleCycleBalanced_and_selfLoopPos_iff_partition`,
  `SignedGraphBalance.isBalancedPartition_iff_exists_componentwise_flip`
Tags: signed-graphs, graph-balance, connectivity
MSC: 05C22
-/

/-!
# Upstream license notice

MIT License

Copyright (c) 2026 Takuya Nemoto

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
