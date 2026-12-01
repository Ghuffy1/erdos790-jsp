# JSP-000649 Lean kernel verification

On December 1, 2026, Lean's standard checker replayed `Erdos790JSP.StatementBridge` and its entire import closure into a fresh kernel environment. The checker completed in 5,826.16 seconds with exit code 0. The source and dependency pins in the previously audited build were checked before loading its compiled artifacts. This result resolves the timeout recorded in the [original verification report](https://github.com/Ghuffy1/erdos790-jsp/blob/22cf5480ffb8aaa9c0f3443c9c0a8457fe8285ab/verification/REPORT.md). See the [stock checker log](stock-checker.log).

A separate targeted replay on the same pinned artifacts checked all 18 theorem targets listed in the [submitted audit file](https://github.com/Ghuffy1/erdos790-jsp/blob/0a69771b18df655fe47af2d5fb78a7d125fcd5f0/Erdos790JSP/Audit.lean). Their transitive dependencies contained 109,794 theorem entries and 138,511 total declarations. The axiom scan found no axioms outside the allowlist `propext`, `Classical.choice`, and `Quot.sound`. The [driver](ReplaySubmittedTargets.lean) gathers the referenced constants, checks that allowlist, and replays the resulting declarations into a fresh Lean kernel. See the [targeted replay log](result.log).

Both checks used submitted proof commit `0a69771b18df655fe47af2d5fb78a7d125fcd5f0`, Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and vendored OAI `4eaee87548250b2682affda7d05d947c05554bae`.

To reproduce, build the pinned sources from the root of this evidence revision, then run both checks.

```sh
lake build
lake env leanchecker --fresh -v Erdos790JSP.StatementBridge
lake env lean verification/2026-12-01-target-replay/ReplaySubmittedTargets.lean
```

| File | SHA-256 |
| --- | --- |
| `stock-checker.log` | `3eecff778f73e2de89fd40e0e7b9b1ea6ee4b8125b1ad76f173ebcaefc956b8a` |
| `ReplaySubmittedTargets.lean` | `009a25445ce7dd87d614bc9832af996ed54b20c8d4e6dfa90cd1d3ae1640a323` |
| `result.log` | `070797ec416bea5acbb2faef02dcfa865bd1931df67119abb1db9f89799a3857` |
