# JSP-000649 source rebuild and axiom audit

The December 2, 2026 Windows build completed successfully with 13,202 Lake jobs. It built the submitted `Erdos790JSP.StatementBridge` and `Erdos790JSP.Audit` targets from the exact proof checkout. The build reused compiled artifacts for pinned Git packages, including Mathlib, and rebuilt the required local and vendored Lean modules. The build log includes 26 linter and deprecation warnings.

A direct run of the pinned `Erdos790JSP/Audit.lean` also completed. Both logs contain all 18 expected target declarations with transitive axioms `propext`, `Classical.choice`, and `Quot.sound`.

| Item | Revision |
| --- | --- |
| Submitted proof | `0a69771b18df655fe47af2d5fb78a7d125fcd5f0` |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Vendored OAI source | `4eaee87548250b2682affda7d05d947c05554bae` |

The checkout was verified clean at the pin, and all nine Git package revisions matched `lake-manifest.json`. After obtaining the pinned packages, run from the proof repository root.

```sh
git checkout --detach 0a69771b18df655fe47af2d5fb78a7d125fcd5f0
lake exe cache get
lake build +Erdos790JSP.StatementBridge +Erdos790JSP.Audit
lake env lean Erdos790JSP/Audit.lean
```

The [December 1 kernel replay](../2026-12-01-target-replay/README.md) used compiled artifacts from the earlier audited build of the same pin. It includes the successful stock replay of the full `StatementBridge` import closure and the targeted replay of all 18 declarations and their dependencies.

| Log | SHA-256 |
| --- | --- |
| [build.log](build.log) | `299e81111caeb711e2dfe299b1025057578d08a58624610e7111899d0d619864` |
| [axioms.log](axioms.log) | `7e1a5599b941475895456eade1e4e79d61622983a6f6ec8427052d559dfea47d` |
