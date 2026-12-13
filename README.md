# Erdős Problem 1148 — weaker variant

Proves `Erdos1148.erdos_1148.variants.weaker` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/1148.lean`, statement byte-identical,
fetched 2026-12-11):

> Every natural `n` can be written as `n = x^2 + y^2 - z^2` with
> `x^2, y^2, z^2 ≤ n + 2√n`.

This is the weaker form reported as "obvious" in [Va99] (Various, *Some of
Paul's favorite problems*, Budapest, July 1999). The proof is elementary:
parity cases on `n - ⌊√n⌋^2` (see `Solution.lean`).

**Scope:** this does *not* prove the main problem (bound `≤ n` for all large
`n`), settled by Chojecki (2026) and formalized elsewhere
(plby/lean-proofs, linked from formal-conjectures). Classical result,
formalized — not new mathematics.

## Layout (Palomar-style)

- `Challenge.lean` — statement + definition, `sorry` body.
- `Solution.lean` — the proof, zero sorry, standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`; audited in CI).
- `comparator.json`, `formalization.yaml` — submission packaging (draft,
  not submitted).

## Main statement: exact residual (`MainReduction.lean`)

The main `≤ n` statement is **not** proved here (Chojecki 2026, via Duke-type
equidistribution; Lean formalisation elsewhere). `MainReduction.lean` proves
unconditionally that, with `r = n - ⌊√n⌋^2`, every `n` with `r % 4 ≠ 2` has a
bounded representation by explicit construction, that in the residual class
`r % 4 = 2` any bounded representation must have `x, y < ⌊√n⌋`, and hence that
the main statement is equivalent to its restriction to `r % 4 = 2`. The
residual is stated, not discharged — no conditional result is dressed as a solve.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
