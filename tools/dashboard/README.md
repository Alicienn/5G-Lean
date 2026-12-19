# Progress dashboard

`build.py` generates a static site (`site/index.html`) from data already in the
repository and from the CI `coverage` artifact. No LLM is involved.

Inputs: `build/coverage.json` (CI), `specs/specs.lock`, `specs/scope_summary.csv`,
`tools/dashboard/bricks.json` (components; edit `status` and `prs` in the PR that
changes them) and `tools/dashboard/names.json` (short TS titles).

Per-TS status: Merged when at least 99 % of the requirements are linked, In
progress when some are, Not started otherwise.

Local run: `python3 -I tools/dashboard/build.py build/coverage.json site`.

`.github/workflows/dashboard.yml` runs after every green CI run on `main` and
deploys the site to GitHub Pages. One-time setup: Settings > Pages > Source:
GitHub Actions.
