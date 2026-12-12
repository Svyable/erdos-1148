/-
  Erdős Problem 1148, main statement (`≤ n`): exact residual reduction.

  This file does NOT prove the main problem. The main statement
  (`∀ᶠ n, ∃ x y z, n = x^2 + y^2 - z^2 ∧ x^2, y^2, z^2 ≤ n`) was settled by
  Chojecki (2026) via Duke-type equidistribution, and a Lean formalisation
  exists elsewhere (plby/lean-proofs, linked from formal-conjectures).
  `Solution.lean` in this repo proves only the weaker all-`n` variant with
  bound `n + 2√n`.

  What is proved here, unconditionally and elementarily, is the exact
  location of the difficulty. Write `u = ⌊√n⌋` and `r = n - u^2 ∈ [0, 2u]`.

  * `boundedRep_of_mod_ne_two`: if `r % 4 ≠ 2`, a bounded representation
    exists for every such `n`, by explicit construction
    (`r` odd: `(u, k+1, k)`; `r = 4k+4`: `(u, k+2, k)`; `r = 0`: `(u,0,0)`).
  * `sqrt_lt_of_mod_two`: if `r % 4 = 2`, no bounded representation can use
    `x = u` or `y = u` (a difference of two squares is never `2 mod 4`),
    so every representation must drop strictly below `⌊√n⌋` in both
    positive slots. This is why the elementary argument stops exactly here.
  * `main_iff_residual`: the main statement (in `∃ N, ∀ n ≥ N` form) is
    equivalent to its restriction to the residual class `r % 4 = 2`.

  So the flip lemma for any future elementary attack is exactly:
  bounded representations for large `n` with `n - ⌊√n⌋^2 ≡ 2 (mod 4)`,
  necessarily with `x, y < ⌊√n⌋`. Nothing conditional is assumed; the
  residual is stated, not discharged.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos1148

/-- The main-problem property, same shape as `Erdos1148Prop` in
formal-conjectures `FormalConjectures/ErdosProblems/1148.lean`. -/
def BoundedRep (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧ x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n

/-- Every `n` whose offset `r = n - ⌊√n⌋^2` is not `2 mod 4` has a bounded
representation, by explicit construction. -/
theorem boundedRep_of_mod_ne_two (n : ℕ)
    (h : (n - Nat.sqrt n ^ 2) % 4 ≠ 2) : BoundedRep n := by
  set u := Nat.sqrt n with hu
  have hu2 : u ^ 2 ≤ n := by
    rw [hu, pow_two]; exact Nat.sqrt_le n
  have hlt : n < (u + 1) ^ 2 := by
    have h' := Nat.lt_succ_sqrt n
    rw [← hu] at h'
    simpa [pow_two] using h'
  have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
  set r := n - u ^ 2 with hr
  have hr_le : r ≤ 2 * u := by omega
  have hn : n = u ^ 2 + r := by omega
  clear_value r u
  have sq_le : ∀ {a : ℕ}, a ≤ u → a ^ 2 ≤ n :=
    fun ha => le_trans (Nat.pow_le_pow_left ha 2) hu2
  rcases Nat.even_or_odd r with hev | hod
  · -- `r` even and `r % 4 ≠ 2`, so `r % 4 = 0`.
    obtain ⟨k, hk⟩ := hev
    have h4 : r % 4 = 0 := by omega
    obtain ⟨m, hm⟩ : 4 ∣ r := Nat.dvd_of_mod_eq_zero h4
    rcases m with _ | j
    · refine ⟨u, 0, 0, ?_, hu2, by simp, by simp⟩
      simp at hm; omega
    · -- `r = 4j + 4`; take `(x, y, z) = (u, j+2, j)`, since
      -- `(j+2)^2 - j^2 = 4j + 4 = r` and `j + 2 ≤ u` from `4j + 4 ≤ 2u`.
      have hk' : r = 4 * j + 4 := by rw [hm]; ring
      have hj : j + 2 ≤ u := by omega
      refine ⟨u, j + 2, j, ?_, hu2, sq_le hj, sq_le (by omega)⟩
      have e : (j + 2) ^ 2 = j ^ 2 + (4 * j + 4) := by ring
      omega
  · -- `r = 2k + 1` odd; take `(x, y, z) = (u, k+1, k)`.
    obtain ⟨k, hk⟩ := hod
    have hk1 : k + 1 ≤ u := by omega
    refine ⟨u, k + 1, k, ?_, hu2, sq_le hk1, sq_le (by omega)⟩
    have e : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    omega

/-- In the residual class `r % 4 = 2`, no bounded representation can use
`x = ⌊√n⌋` or `y = ⌊√n⌋`: that would force a difference of two squares to
equal `r ≡ 2 (mod 4)`, impossible. Hence `x, y < ⌊√n⌋` in any bounded
representation. -/
theorem sqrt_lt_of_mod_two {n x y z : ℕ}
    (hmod : (n - Nat.sqrt n ^ 2) % 4 = 2)
    (hn : n = x ^ 2 + y ^ 2 - z ^ 2)
    (hx : x ^ 2 ≤ n) (hy : y ^ 2 ≤ n) (_hz : z ^ 2 ≤ n) :
    x < Nat.sqrt n ∧ y < Nat.sqrt n := by
  set u := Nat.sqrt n with hu
  have hu2 : u ^ 2 ≤ n := by
    rw [hu, pow_two]; exact Nat.sqrt_le n
  clear_value u
  have hxu : x ≤ u := by
    by_contra hc
    push Not at hc
    have : (u + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hc 2
    have hlt : n < (u + 1) ^ 2 := by
      have h' := Nat.lt_succ_sqrt n
      rw [← hu] at h'
      simpa [pow_two] using h'
    omega
  have hyu : y ≤ u := by
    by_contra hc
    push Not at hc
    have : (u + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hc 2
    have hlt : n < (u + 1) ^ 2 := by
      have h' := Nat.lt_succ_sqrt n
      rw [← hu] at h'
      simpa [pow_two] using h'
    omega
  -- A difference of squares is never `2 mod 4`.
  have key : ∀ a b : ℕ, a ^ 2 ≠ b ^ 2 + (n - u ^ 2) := by
    intro a b hab
    rcases Nat.even_or_odd a with ⟨a', ha'⟩ | ⟨a', ha'⟩ <;>
      rcases Nat.even_or_odd b with ⟨b', hb'⟩ | ⟨b', hb'⟩ <;>
      subst ha' <;> subst hb' <;>
      · have ea : (a' + a') ^ 2 = 4 * a' ^ 2 := by ring
        have eb : (b' + b') ^ 2 = 4 * b' ^ 2 := by ring
        have ea' : (2 * a' + 1) ^ 2 = 4 * (a' ^ 2 + a') + 1 := by ring
        have eb' : (2 * b' + 1) ^ 2 = 4 * (b' ^ 2 + b') + 1 := by ring
        omega
  constructor
  · rcases lt_or_eq_of_le hxu with h | h
    · exact h
    · exfalso; subst h; apply key y z; omega
  · rcases lt_or_eq_of_le hyu with h | h
    · exact h
    · exfalso; subst h; apply key x z; omega

/-- The main statement is equivalent to its restriction to the residual
class `n - ⌊√n⌋^2 ≡ 2 (mod 4)`. The forward direction is trivial; the
reverse is `boundedRep_of_mod_ne_two`. This is a reduction, not a proof
of the main statement: the residual class is exactly where Chojecki's
Duke-type input is consumed. -/
theorem main_iff_residual :
    (∃ N, ∀ n ≥ N, BoundedRep n) ↔
    (∃ N, ∀ n ≥ N, (n - Nat.sqrt n ^ 2) % 4 = 2 → BoundedRep n) := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn _ => hN n hn⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    by_cases hmod : (n - Nat.sqrt n ^ 2) % 4 = 2
    · exact hN n hn hmod
    · exact boundedRep_of_mod_ne_two n hmod

#print axioms boundedRep_of_mod_ne_two
#print axioms sqrt_lt_of_mod_two
#print axioms main_iff_residual

end Erdos1148
