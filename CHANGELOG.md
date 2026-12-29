# Changelog

## 2026-12-29T15:29:31Z

- Summary: Add Line-1 GitHub Sponsors link to `README.md`, add `.github/FUNDING.yml` (`github: [staccDOTsol]`), and refresh `SHA256SUMS.txt`. No proof, code, data, or `LICENSE` files modified.
- Changed files: `README.md`, `.github/FUNDING.yml`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- Metric delta: none (documentation and repository funding metadata only).
- Verification status: all proof/code/data SHA-256 checksums unchanged; `SHA256SUMS.txt` verified OK.

## 2026-12-29T14:32:00Z - Initial standalone proof of `sat*(n, Vhat) = n + 2`

- **Summary:** Published standalone zero-import, zero-Mathlib Lean `4.37.1` proof establishing exact `sat*(n, Vhat) = n + 2` for all `n >= 2` (resolving the conjecture of Ivan and Jaffe, `arXiv:2610.06527v1`) and `sat*(n, V) >= n + 1` for all `n >= 1` (matching Ferrara et al. 2017, `arXiv:1701.03010`).
- **Changed files:** Added `VHatExact.lean`, `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Lower bound on `sat*(n, Vhat)` improved from `n / 2 + 2` (`arXiv:2610.06527v1`) to the exact value `n + 2` for all `n >= 2` (`2.0x` exact improvement, matching the upper bound construction `upperFam n`). `VHatExact.lean`: `5,297` lines, `287,234` bytes, SHA-256 `feb1e735f07529dba149ed8fc6bf99391d638d1641ddff853885d34a5c5adb2c`.
- **Verification status:** `elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false VHatExact.lean` exits `0` with `0` errors, `0` warnings, `0` imports, `0` `sorry`, `0` `native_decide`, `0` `set_option`. All `5/5` main theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`isVHat_gives_embedding`: `0` axioms). Independent double-review passed prior to publication.
