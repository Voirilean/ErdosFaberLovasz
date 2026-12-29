# Erdős-Faber-Lovász conjecture

## Formalization Goal

形式化Kang D Y, Kelly T, Kühn D, et al. A proof of the Erd\H {o} s-Faber-Lov\'asz conjecture[J]. arXiv preprint arXiv:2101.04698, 2021.。

## Project Layout (Module Root: `ErdosFaberLovasz`)

- `OVERVIEW.md`: High-level project overview and roadmap.
- `docs/`: Reference papers and mathematical notes (`docs/shared/` is writable by agents for sharing papers and reference notes).
- `src/ErdosFaberLovasz.lean`: Auto-generated umbrella module exporting `ErdosFaberLovasz.Specs.*` and `ErdosFaberLovasz.Impl.*`.
- `src/ErdosFaberLovasz/Specs/`: Shared formal definitions and interface specifications (immutable once published).
- `src/ErdosFaberLovasz/Impl/`: Implementation and proof modules owned by cards (strictly forbidden from importing `Targets.*`).
- `src/Targets/<CardCode>.lean`: Private per-card verification targets (never exported to downstream projects).
- `.deps/<upstream-slug>/`: Read-only view of pinned upstream project dependencies (`OVERVIEW.md` and exported `src/<UpstreamModuleRoot>/**`).
- `notes/<CardCode>.tex`: Per-card mathematical proof notes.
- `test/Test/AxiomAudit.lean`: Auto-generated explicit axiom audit script.
