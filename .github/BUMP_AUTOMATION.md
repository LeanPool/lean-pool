# Automated Mathlib bumps

Version bumps run nightly on the Lean VM through the privately operated
`lean-pool-automation` repository. That repository owns the controller, tests,
repair prompts, account selection and deployment configuration.

The controller preserves a full-history bump checkout, uses Codex subscription
accounts through `cx`, validates the existing build and quality gates, and opens
a draft content PR for review. Execution logs, credentials and operator
instructions are maintained privately with the automation.

GitHub-hosted runners no longer perform migrations. Normal required PR checks
continue to run on the resulting content changes.

## Tau Ceti pin

Keep Tau Ceti aligned with Lean Pool's Lean and Mathlib versions. Before replacing
the commit pin with a release tag, verify that the tag provides both imports used by
Lean Pool.

- `TauCeti.Geometry.Manifold.ContMDiff.LocalRepresentative`
- `TauCeti.Probability.BrownianMotion.Vector.Basic`

Pin a tag, never an untagged commit: only tags have a published build. CI, and
`lake cache get --package=TauCeti --mappings-only` on your machine, then download
Tau Ceti instead of compiling it.
