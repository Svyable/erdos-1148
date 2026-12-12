/-
  Erdős Problem 1148, variant `weaker` — Solution.

  Proves `Erdos1148.erdos_1148.variants.weaker`, with statement and
  definition identical to `Challenge.lean` / formal-conjectures
  `FormalConjectures/ErdosProblems/1148.lean` (main, fetched 2026-12-11):
  every natural `n` is `x^2 + y^2 - z^2` with `x^2, y^2, z^2 ≤ n + 2√n`.

  Proof (the "obvious" argument reported in [Va99]). Let `u = ⌊√n⌋` and
  `r = n - u^2 ∈ [0, 2u]`. It suffices to get each square `≤ n + 2u`,
  since `u ≤ √n`.

  - `r = 0`: `(x, y, z) = (u, 0, 0)`.
  - `r = 2k + 1` odd: `(x, y, z) = (u, k + 1, k)`, using
    `(k+1)^2 - k^2 = 2k + 1 = r` and `k + 1 ≤ u`.
  - `r = 2k` even, `k ≥ 1`: `(x, y, z) = (u + 1, u - k, u - k + 1)`,
    using `(u+1)^2 - ((u-k+1)^2 - (u-k)^2) = (u+1)^2 - (2(u-k)+1) = n`
    and `(u+1)^2 = n + 2(u-k) + 1 ≤ n + 2u - 1`.

  Classical elementary result; no new mathematics claimed. Scope: this
  is the weaker all-`n` variant only, not the main `≤ n` problem.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith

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
  intro n
  set u := Nat.sqrt n with hu
  have hu2 : u ^ 2 ≤ n := by
    rw [hu, pow_two]; exact Nat.sqrt_le n
  have hlt : n < (u + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt n
    rw [← hu] at h
    simpa [pow_two] using h
  have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
  have hr : n - u ^ 2 ≤ 2 * u := by omega
  -- A natural bound `k ^ 2 ≤ n + 2 * u` gives the real bound, since `u ≤ √n`.
  have key : ∀ k : ℕ, k ^ 2 ≤ n + 2 * u → (k ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n := by
    intro k hk
    have husqrt : (u : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg u)]
      exact ⟨by exact_mod_cast hu2, Nat.cast_nonneg n⟩
    have hcast : ((k ^ 2 : ℕ) : ℝ) ≤ n + 2 * u := by exact_mod_cast hk
    push_cast at hcast ⊢
    linarith
  have sq_le_of_le : ∀ {a : ℕ}, a ≤ u → a ^ 2 ≤ n + 2 * u := by
    intro a ha
    have h : a ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left ha 2
    omega
  rcases Nat.even_or_odd (n - u ^ 2) with hev | hod
  · rcases eq_or_ne (n - u ^ 2) 0 with h0 | h0
    · refine ⟨u, 0, 0, ?_, key u (by omega), key 0 (by simp), key 0 (by simp)⟩
      omega
    · obtain ⟨k, hk⟩ := hev
      -- `n - u^2 = 2k` with `k ≥ 1`; take `x = u+1`, `y = u-k`, `z = u-k+1`.
      have hn : n = u ^ 2 + 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have hku : k ≤ u := by omega
      refine ⟨u + 1, u - k, u - k + 1, ?_, key _ ?_, key _ ?_, key _ ?_⟩
      · have e1 : (u - k + 1) ^ 2 = (u - k) ^ 2 + 2 * (u - k) + 1 := by ring
        have e2 : 2 * (u - k) = 2 * u - 2 * k := by omega
        omega
      · omega
      · exact sq_le_of_le (Nat.sub_le u k)
      · exact sq_le_of_le (by omega)
  · obtain ⟨k, hk⟩ := hod
    -- `n - u^2 = 2k+1`; take `x = u`, `y = k+1`, `z = k`, so
    -- `y^2 - z^2 = 2k+1 = n - u^2`.
    have hn : n = u ^ 2 + (2 * k + 1) := by omega
    have hku : k + 1 ≤ u := by omega
    refine ⟨u, k + 1, k, ?_, key u (by omega), key (k + 1) ?_, key k ?_⟩
    · have e1 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    · exact sq_le_of_le hku
    · exact sq_le_of_le (by omega)

#print axioms erdos_1148.variants.weaker

end Erdos1148
