<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorem 1.1 is proved given one cited elliptic result of Chen, Holmer and Shen, listed below. This result is an explicit hypothesis. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof establishes the stated implication. | Passed |
| nanoda | An independent checker verified the proof exported for comparison. | Passed |
| Comparator | The Lean theorem proved by the library matches the separate Lean statement. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_critical_heat_changing_shapes/
<!-- LIVE-LINKS-END -->

# Fixed-Profile Soliton Resolution Fails for the 5D Energy-Critical Heat Equation: A Bounded Solution Changes Shape Forever

Dave Goel

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_critical_heat_changing_shapes). See also [the first edition](https://doi.org/10.5281/zenodo.25737133).

Lean 4 source: https://github.com/david44hello/paper_critical_heat_changing_shapes/tree/main/lean

## The result

[Theorem 1.1](CriticalHeat/Main.lean) constructs a classical solution of the focusing critical heat equation in five space dimensions. It stays uniformly bounded for all forward times. The initial data have finite Dirichlet energy and lie outside L². The same solution has all three properties below.

1. Its trajectory is precompact in the homogeneous energy space, and the integral of the squared L² norm of its time derivative is finite.
2. Its strong limits as time tends to infinity form an embedded C¹ arc of sign-changing stationary states. All belong to one conformal orbit, with scalar weight given by the absolute Jacobian determinant to the power 3/10. No two distinct states on the arc agree up to translation, dilation, orthogonal transformation and sign.
3. No fixed finite list of nonzero finite-energy C² stationary profiles with asymptotically separated parameters approximates the solution with gradient error tending to zero in L² along the full time axis. The active sublist may change with time. Separation is required for each pair only along the times when both profiles are active. Each term may be translated, rescaled, rotated, reflected and multiplied by a sign.

The Lean statement excludes such resolution for classical C² stationary profiles and [for finite lists of arbitrary measurable L² vector fields](CriticalHeat/Rough.lean) transported in gradient coordinates with the same separation condition. These include gradients of finite-energy weak stationary solutions. [The closing remark of Section 6](CriticalHeat/FreeEvolution.lean) is also proved in the library. It allows an additional free heat term with any finite-energy gradient as initial datum.

## What is assumed

The Lean proof takes the stationary result of Chen, Holmer and Shen as an explicit hypothesis. Its hypothesis [`StationaryInput.CHS`](CriticalHeat/Defs.lean) is the single-node stationary result of Chen, Holmer and Shen, [Section 3.1, equations (3.1) and (3.2), Lemma 3.1 and Appendix C](https://arxiv.org/pdf/2611.17243v2#page=11). It gives a one-node profile that is C² on the closed interval with strictly negative derivative in the interior, its C² stationary representative normalized to give nonlinear coefficient one and its full fifteen-dimensional weak kernel of conformal directions, whose scalar elements lie in L². That external result is not proved here. All twelve conditions refer to the same profile. In particular the hypothesis includes its C² regularity, strictly negative slope at the node and the L² property of the original kernel. The proof uses this explicit profile in place of the general regularity and Hopf lemma arguments of Section 2. It derives the transformed modes and their decay in Lean. No step of the paper's heat-flow argument is assumed.

The [reading guide](WHAT_TO_READ.md) follows the construction. The [claim map](CLAIM_MAP.tsv) locates the supporting lemmas. Only Theorem 1.1 is selected for comparison.

## How to verify

Install Lean through elan, Python 3, Git, Bash and GNU coreutils. The project uses Lean and Mathlib 4.37.1. From this directory run

```sh
./scripts/check.sh
```

The script checks source hashes, builds the solution, reports the type and axioms of the main theorem, and checks the axiom report. The last line on success is `PASS Build and axiom audit`.

To compare the solution against the separate statement, run

```sh
lake --no-cache comparator
```

The expected final message is `Your solution is okay!`. The single open proof in [RegistryChallenge.lean](RegistryChallenge.lean) specifies the comparison target. [RegistrySolution.lean](RegistrySolution.lean) imports the proved theorem. The proof library has no open proofs.

Copyright (C) Dave Goel 2026–now. The new Lean code and documentation in this submission are licensed under [CC-BY-NC-SA-4.0](../LICENSE).

The original fixed-point and local-flow files identified in [NOTICE](../NOTICE) retain their Apache 2.0 terms.
