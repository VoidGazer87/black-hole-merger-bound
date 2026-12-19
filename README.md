# A charge-aware Hawking bound for black hole mergers

When black holes merge, part of their mass escapes as gravitational waves.
Hawking's area theorem limits how much. This repository extends that limit to
N black holes with any spins and charges, and shows it depends only on the
net charge-to-mass ratio q = Q/M:

- η ≤ 1 − 1/(2√N) − (√N/2)·q²  when |q| ≤ 1/√N
- η ≤ 1 − |q|  always

Examples: two black holes with zero net charge can radiate at most ≈ 64.6%;
like-charged extremal black holes cannot radiate at all.

The full proof is machine-checked in Lean 4 with Mathlib (no `sorry`).
See `BlackHoleMerger.lean` for the statement, assumptions, related papers,
and instructions to verify it.

Prepared with the help of Claude (Anthropic), December 2026.
