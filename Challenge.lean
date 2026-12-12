/-
  Erdős Problem 1148, variant `weaker` — Challenge (Palomar-style package).

  Statement and definition copied byte-for-byte from
  `FormalConjectures/ErdosProblems/1148.lean`
  (google-deepmind/formal-conjectures, `main`, fetched live 2026-12-11;
  `erdos_1148.variants.weaker` there is still `sorry` with no
  `formal_proof` link, and a full Palomar registry scan on 2026-12-11
  found no entry for problem 1148).

  [Va99] reports this weaker form — with `≤ n + 2√n` in place of `≤ n` —
  is "obvious". This package proves exactly that variant, for every `n`.
  It does NOT prove the main problem (`∀ᶠ n`, bound `≤ n`), which was
  settled by Chojecki [Ch26] and is formalized elsewhere (plby/lean-proofs,
  linked from formal-conjectures).

  `Solution.lean` proves the theorem; it does not import this file
  (Palomar convention: the comparator checks the two agree).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Erdos1148

/--
The weaker property: $n = x^2 + y^2 - z^2$ such that $\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n

/--
[Va99] reports this is 'obvious' if we replace $\leq n$ with $\leq n+2\sqrt{n}$.
-/
theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  sorry

end Erdos1148
