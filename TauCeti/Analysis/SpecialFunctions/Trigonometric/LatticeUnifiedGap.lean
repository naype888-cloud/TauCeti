/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.CoherenceConstant

/-!
# Lattice spectral gap, dimensionless mass constant, and unified lattice gap

On the open `N`-site tight-binding chain the two lowest levels of `H = -t · A(P_N)` (`t > 0`)
are `-2 t cos (π / (N + 1))` and `-2 t cos (2π / (N + 1))` (Brouwer–Haemers, *Spectra of Graphs*,
§1.4.4, p. 9), so their difference in units of `t` is `chainSpectralGap N`. The dimensionless
mass constant is `massConstantSq d = C_N(d)² - 1`, and the unified lattice gap is the smaller of
the two.

## Main results

* `chainSpectralGap_pos`, `chainSpectralGap_four`: the gap is positive for `2 ≤ N` and `= 1`
  at `N = 4`.
* `massConstantSq_eq_zero_iff`, `massConstantSq_pos`, `massConstantSq_four_eq`: the mass
  constant vanishes exactly at `d = 2, 3`, lies in `(0, π² / 3 - 3)` for `4 ≤ d`, and equals
  `(94 - 42 √5) / 5` at `d = 4`.
* `latticeUnifiedGap_pos`, `latticeUnifiedGap_four_four`.
-/

@[expose] public section

namespace TauCeti.Coherence

open Real

/-- Dimensionless spectral gap `2 cos (π / (N + 1)) - 2 cos (2π / (N + 1))` of the open chain,
in units of the hopping `|t|`. -/
noncomputable def chainSpectralGap (N : ℕ) : ℝ :=
  2 * cos (π / (N + 1)) - 2 * cos (2 * π / (N + 1))

/-- Dimensionless mass constant `C_N(d)² - 1`. -/
noncomputable def massConstantSq (d : ℕ) : ℝ := CoherenceConstantSq d - 1

/-- Unified lattice gap: the smaller of the chain spectral gap and the mass constant. -/
noncomputable def latticeUnifiedGap (N d : ℕ) : ℝ := min (chainSpectralGap N) (massConstantSq d)

/-- The open-chain spectral gap is positive for `2 ≤ N`. -/
theorem chainSpectralGap_pos {N : ℕ} (hN : 2 ≤ N) : 0 < chainSpectralGap N := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := cos_lt_cos_of_nonneg_of_le_pi (x := π / (N + 1)) (y := 2 * π / (N + 1))
    (by positivity) ((div_le_iff₀ hN1).mpr (by nlinarith [pi_pos]))
    (div_lt_div_of_pos_right (by linarith [pi_pos]) hN1)
  unfold chainSpectralGap
  linarith

/-- At `N = 4` the spectral gap is `φ - (φ - 1) = 1`. -/
theorem chainSpectralGap_four : chainSpectralGap 4 = 1 := by
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  have h2 : cos (2 * π / 5) = 2 * cos (π / 5) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  unfold chainSpectralGap
  rw [h5, h2, cos_pi_div_five]
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

/-- The mass constant vanishes exactly at `d = 2, 3`. -/
theorem massConstantSq_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) :
    massConstantSq d = 0 ↔ d = 2 ∨ d = 3 := by
  rw [massConstantSq, sub_eq_zero]
  exact (CoherenceConstantSq_eq_one_iff hd).trans (by omega)

/-- For `4 ≤ d`, `0 < massConstantSq d < π² / 3 - 3`. -/
theorem massConstantSq_pos {d : ℕ} (hd : 4 ≤ d) :
    0 < massConstantSq d ∧ massConstantSq d < π ^ 2 / 3 - 3 := by
  have h1 := one_lt_CoherenceConstantSq d hd
  have hlt := CoherenceConstant_lt_CoherenceConstantInf hd
  have h0 : 0 ≤ CoherenceConstantSq d := by linarith
  have hsq : CoherenceConstantSq d < π ^ 2 / 3 - 2 := by
    unfold CoherenceConstant CoherenceConstantInf at hlt
    exact (Real.sqrt_lt_sqrt_iff h0).mp hlt
  exact ⟨by unfold massConstantSq; linarith, by unfold massConstantSq; linarith⟩

/-- Closed form of the mass constant at `d = 4`. -/
theorem massConstantSq_four_eq : massConstantSq 4 = (94 - 42 * √5) / 5 := by
  rw [massConstantSq, CoherenceConstantSq_four_eq]
  ring

/-- The unified lattice gap is positive for `2 ≤ N` and `4 ≤ d`. -/
theorem latticeUnifiedGap_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 4 ≤ d) :
    0 < latticeUnifiedGap N d :=
  lt_min (chainSpectralGap_pos hN) (massConstantSq_pos hd).1

/-- At `N = d = 4` the mass constant is the smaller gap. -/
theorem latticeUnifiedGap_four_four : latticeUnifiedGap 4 4 = massConstantSq 4 := by
  rw [latticeUnifiedGap, chainSpectralGap_four]
  refine min_eq_right ?_
  have h5 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [massConstantSq_four_eq]
  linarith

end TauCeti.Coherence
