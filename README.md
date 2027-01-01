# palomar-multikrum-counterexample

Palomar registry submission for the Lean 4 formalization behind
[hexagon:2701.00815v1](https://hexagonmath.org/2701.00815v1) —
*Deterministic Hierarchical Multi-Krum Composition Is False: A
Machine-Checked Counterexample and a Probabilistic Repair — The
Credited-Weight Guard Does Not Compose* (Ryan Williams, Sovereign Mohawk
Proto LLC; ORCID 0009-0005-1126-7004).

## Results registered

- `hierarchical_composition_counterexample` — the root credited-weight
  guard passes on a five-leaf tree that is 60% Byzantine (child B fails
  locally; binary gate outcomes discard internal Byzantine counts).
- `HTree.fractionSafe_node_of_forall` — the corrected actual-count
  predicate does compose.
- `binomialTail_le_chernoffBoundZ` — exact rational Chernoff bound
  `P(X ≥ k) ≤ (1-p+pz)ⁿ / zᵏ` in the i.i.d. Bernoulli(p) model.
- `multikrum_guard_failure_deployment_scale` — 200 committees of 50,000
  at p = 1/10: model probability that any committee reaches the Multi-Krum
  precondition threshold (`guardThreshold 50000 = 24999`) is at most
  `400 / 10^1000`.

## Claim boundary

The counterexample disproves deterministic composition only for the
credited-weight / binary-gate guard as formalized. The actual-count
predicate composes but a runtime generally cannot observe Byzantine
counts. Probabilistic bounds are conditional on i.i.d. Bernoulli(p)
labeling — not sampling without replacement, adaptive corruption, or
Sybil resistance — and are not deployment guarantees. Committee sizes are
theorem parameters. Multi-Krum selection safety is not settled here.

## Provenance

Ported faithfully (statements unchanged, namespace renamed, module
headers added, toolchain Lean v4.30.0-rc2 → v4.37.1; mutual HTree
counting definitions replaced by equivalent structural-recursor
definitions, values identical) from
[Sovereign-Mohawk-Proto](https://github.com/rwilliamspbg-ops/Sovereign-Mohawk-Proto)
at commit `f82edc86a26ccbbb77a1bfb029ad7ea514854934`
(`proofs/LeanFormalization/Theorem1BFT.lean`, `ProtocolSafety.lean`, and
the union bound from `Theorem4ChernoffBounds.lean`). Developed by the
author with AI assistance (Muse) for porting, claim checking, and
metadata preparation; the author attests personally.

## Layout

- `Challenge.lean` — auditable statement surface (deliberate `sorry`s).
- `Solution.lean` — same declarations, proved; only `propext`,
  `Classical.choice`, `Quot.sound`.
- `comparator.json`, `formalization.yaml`, `lakefile.toml`,
  `lean-toolchain` (Lean/Mathlib v4.37.1), `lake-manifest.json`,
  `LICENSE` (Apache-2.0, matching the source repository).

Build: `lake exe cache get && lake build`, then `lake comparator`
against `comparator.json`.
