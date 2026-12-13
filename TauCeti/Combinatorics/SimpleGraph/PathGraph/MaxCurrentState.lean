/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The maximal-current state of the path and its uncertainty ratio

On `Fin d` let `X` be the position operator `diag (1, …, d)`, let `H = -A(P_d)` be the
path Hamiltonian, and let `ψ` be the maximal-current state
`ψ x = sin (π (x + 1) / (d + 1)) · i ^ x`, built from the sine vector
`TauCeti.pathSinVec d 1`. The commutator expectation is
`|⟨ψ, [X, H] ψ⟩| / ‖ψ‖² = 2 cos (π / (d + 1)) = λ₁(P_d)`
(`SimpleGraph.largestEigenvalue_pathGraph`), the variances are
`ΔH² = 4 (d - 1) / (d + 1) · sin² (π / (d + 1))` and
`ΔX² = ((d + 1)² + 2) / 12 - 1 / (2 sin² (π / (d + 1)))`, and the squared uncertainty
ratio `(2 ΔX ΔH / |⟨[X, H]⟩|)²` is the closed form `coherenceConstantSq d`. It equals
`1` at `d = 2, 3` and exceeds `1` for every `d ≥ 4`, so for `d ≥ 4` equality in the
commutator uncertainty inequality fails for this pair and state: no imaginary
proportionality `(X - a) ψ = i μ (H - b) ψ` holds. This is the finite-dimensional
equality-criterion check for the position–Hamiltonian pair on the path; the continuous
Gaussian minimizers are a separate statement and are not claimed here.

References: the path spectrum and sine vectors are Brouwer–Haemers, *Spectra of Graphs*,
Springer Universitext (2012), §1.4.4, p. 9, formalized in
`TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum`; the uncertainty forms and the
equality criterion are Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.

## Main results

- `TauCeti.Coherence.coherenceConstantSq_eq_largestEigenvalue` : `C(d)²` through
  `λ₁(P_d)`.
- `TauCeti.Coherence.coherenceConstantSq_two`, `_three`, `_four_eq` : `1`, `1`,
  `(99 - 42 √5) / 5`.
- `TauCeti.Coherence.one_lt_coherenceConstantSq` : `1 < C(d)²` for `4 ≤ d`.
- `TauCeti.Coherence.uncertaintyRatioSq_maxCurrentVec` : the squared uncertainty ratio of
  the maximal-current state is `C(d)²` for `2 ≤ d`.
- `TauCeti.Coherence.not_exists_imag_proportionality_maxCurrentVec` : for `4 ≤ d` no
  imaginary proportionality holds for the pair `(X, H)` at `ψ`.
-/

@[expose] public noncomputable section

open Real
open scoped Matrix

namespace TauCeti.Coherence

/-- The fundamental angle `θ_d = π / (d + 1)`. -/
noncomputable def coherenceTheta (d : ℕ) : ℝ := π / ((d : ℝ) + 1)

/-- `C(d)²` in closed form, a function of the size `d` only. For `2 ≤ d` it is the squared
uncertainty ratio `(2 ΔX ΔH / |⟨[X, H]⟩|)²` of the maximal-current state of the path
(`uncertaintyRatioSq_maxCurrentVec`). -/
noncomputable def coherenceConstantSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (((d : ℝ) + 1) * Real.cos (coherenceTheta d) ^ 2) *
    (((((d : ℝ) + 1) ^ 2 + 2) / 6) * Real.sin (coherenceTheta d) ^ 2 - 1)


/-! ## Values at `d = 2, 3, 4, 5` -/

/-- Saturation at `d = 2`: `C(2)² = 1`. -/
theorem coherenceConstantSq_two : coherenceConstantSq 2 = 1 := by
  simp only [coherenceConstantSq, coherenceTheta, Nat.cast_ofNat]
  rw [show (2 : ℝ)+1 = 3 by norm_num, show (2 : ℝ)-1 = 1 by norm_num]
  rw [cos_pi_div_three, sq_sin_pi_div_three]
  norm_num

/-- Saturation at `d = 3`: `C(3)² = 1`. -/
theorem coherenceConstantSq_three : coherenceConstantSq 3 = 1 := by
  simp only [coherenceConstantSq, coherenceTheta, Nat.cast_ofNat]
  rw [show (3 : ℝ)+1 = 4 by norm_num, show (3 : ℝ)-1 = 2 by norm_num]
  rw [cos_pi_div_four, sin_pi_div_four]
  have h2 : (√2)^2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√2 / 2)^2 = (2 : ℝ)/4 := by rw [div_pow, h2]; norm_num
  simp [hs]; norm_num

/-- The first non-saturated value: `C(4)² = (99 - 42 √5) / 5`. -/
theorem coherenceConstantSq_four_eq : coherenceConstantSq 4 = (99 - 42 * √5) / 5 := by
  simp only [coherenceConstantSq, coherenceTheta, Nat.cast_ofNat]
  rw [show (4 : ℝ)+1 = 5 by norm_num, show (4 : ℝ)-1 = 3 by norm_num]
  have hc0 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs5 : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hcos2 : cos (π / 5)^2 = (3 + √5) / 8 := by
    rw [hc0]; ring_nf; simp [hs5]; ring
  have hsin2 : sin (π / 5)^2 = (5 - √5) / 8 := by
    rw [sin_sq, hcos2]; ring
  rw [hcos2, hsin2]
  ring_nf; field_simp; ring_nf; simp [hs5]; ring

private theorem one_lt_coherenceConstantSq_four : 1 < coherenceConstantSq 4 := by
  rw [coherenceConstantSq_four_eq]
  have h5 : (0 : ℝ) < 5 := by norm_num
  rw [one_lt_div h5]
  have h : √5 < (47 : ℝ) / 21 := by
    rw [sqrt_lt (by norm_num : (0 : ℝ) ≤ 5) (by positivity)]; norm_num
  have hs : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  nlinarith [hs, h, sqrt_nonneg 5]

private theorem coherenceConstantSq_five : coherenceConstantSq 5 = (28 : ℝ)/27 := by
  simp only [coherenceConstantSq, coherenceTheta, Nat.cast_ofNat]
  rw [show (5 : ℝ)+1 = 6 by norm_num, show (5 : ℝ)-1 = 4 by norm_num]
  rw [sq_cos_pi_div_six, sin_pi_div_six]
  norm_num

private theorem one_lt_coherenceConstantSq_five : 1 < coherenceConstantSq 5 := by
  rw [coherenceConstantSq_five]; norm_num

/-- The threshold `(d - 1) ((d + 1)² - 4) / ((d - 1) ((d + 1)² + 2) + 3 (d + 1))` for
`cos (π / (d + 1)) ^ 2`: below it, `1 < coherenceConstantSq d`
(`one_lt_coherenceConstantSq_of_cos_lt_thr`). -/
private noncomputable def thrCoherenceConstant (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 - 4) /
    (((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 + 2) + 3 * ((d : ℝ) + 1))

private theorem coherenceConstantSq_eq_cos_form (d : ℕ) (hd : 2 ≤ d) :
    coherenceConstantSq d =
      ((d : ℝ) - 1) / (3 * ((d : ℝ) + 1) * cos (π / ((d : ℝ) + 1)) ^ 2) *
        ((((d : ℝ) + 1) ^ 2 - 4) -
          (((d : ℝ) + 1) ^ 2 + 2) * cos (π / ((d : ℝ) + 1)) ^ 2) := by
  have hcos_ne : cos (π / ((d : ℝ) + 1)) ≠ 0 := by
    have hNpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    refine (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, div_pos pi_pos hNpos], ?_⟩).ne'
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [pi_pos]
  set N := (d : ℝ) + 1
  set c := cos (π / N) ^ 2
  have hs : sin (π / N) ^ 2 = 1 - c := sin_sq _
  have hcos_ne' : cos (π / N) ≠ 0 := by simpa [N] using hcos_ne
  simp only [coherenceConstantSq, coherenceTheta]
  change
      2 * ((d : ℝ) - 1) / (N * cos (π / N) ^ 2) *
          (((N ^ 2 + 2) / 6) * sin (π / N) ^ 2 - 1) =
        ((d : ℝ) - 1) / (3 * N * cos (π / N) ^ 2) *
          ((N ^ 2 - 4) - (N ^ 2 + 2) * cos (π / N) ^ 2)
  rw [hs]
  have hc0 : c ≠ 0 := by
    have : cos (π / N) ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne'
    simpa [c] using this
  have hN0 : N ≠ 0 := by positivity
  simp only [c] at hc0 ⊢
  field_simp [hcos_ne', hN0]
  ring

private theorem one_lt_coherenceConstantSq_of_cos_lt_thr
    (d : ℕ) (hd : 2 ≤ d)
    (hthr : cos (π / ((d : ℝ) + 1)) ^ 2 < thrCoherenceConstant d) :
    1 < coherenceConstantSq d := by
  have hcos_pos : 0 < cos (π / ((d : ℝ) + 1)) := by
    have hNpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    refine cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, div_pos pi_pos hNpos], ?_⟩
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [pi_pos]
  set N := (d : ℝ) + 1
  set c := cos (π / N) ^ 2
  have hcpos : 0 < c := by
    change 0 < cos (π / N) ^ 2
    exact sq_pos_of_pos (by simpa [N] using hcos_pos)
  have hform : coherenceConstantSq d =
      ((d : ℝ) - 1) / (3 * N * c) * ((N ^ 2 - 4) - (N ^ 2 + 2) * c) := by
    simpa [N, c] using coherenceConstantSq_eq_cos_form d hd
  have hden : 0 < 3 * N * c := mul_pos (by positivity) hcpos
  set e := (N ^ 2 - 4) - (N ^ 2 + 2) * c
  have hthr' : c <
      ((d : ℝ) - 1) * (N ^ 2 - 4) /
        (((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N) := by
    simpa [c, N, thrCoherenceConstant] using hthr
  have ha : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden' : 0 < ((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N := by positivity
  have hthr_mul :
      c * (((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N) <
        ((d : ℝ) - 1) * (N ^ 2 - 4) :=
    (lt_div_iff₀ hden').mp hthr'
  have hmul : ((d : ℝ) - 1) * e > 3 * N * c := by
    simp only [e]
    nlinarith [hthr_mul]
  have hgt : ((d : ℝ) - 1) / (3 * N * c) * e > 1 := by
    have : ((d : ℝ) - 1) * e / (3 * N * c) > 1 :=
      (one_lt_div hden).mpr hmul
    convert this using 1; ring
  rwa [hform]

private theorem key_poly_nat (n : ℕ) (hn : 7 ≤ n) :
    ((314 : ℝ)/100)^2 * (1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2)) *
        ((n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4) >
      (9*(n:ℝ) - 12) * (n:ℝ)^2 := by
  by_cases hle : n ≤ 40
  · interval_cases n <;> norm_num
  · have hnR : (41 : ℝ) ≤ n := by exact_mod_cast (show 41 ≤ n by omega)
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 41) hnR
    have h314 : ((314 : ℝ)/100)^2 ≥ (985 : ℝ)/100 := by norm_num
    have hfac : 1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) ≥ (99 : ℝ)/100 := by
      have hle' : ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) ≤
          ((315 : ℝ)/100)^2 / (3 * 41 ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith [hnR]
      have : ((315 : ℝ)/100)^2 / (3 * 41 ^ 2) ≤ (1 : ℝ)/100 := by norm_num
      linarith
    have hden : (n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4 ≥ (n:ℝ)^3 - 2*(n:ℝ)^2 := by
      nlinarith [hnpos]
    have hden' : (n:ℝ)^3 - 2*(n:ℝ)^2 = (n:ℝ)^2 * ((n:ℝ) - 2) := by ring
    have hmain : ((985 : ℝ)/100) * ((99 : ℝ)/100) * ((n:ℝ) - 2) >
        9 * (n:ℝ) - 12 := by
      nlinarith [hnR]
    have hfacpos : (0 : ℝ) < 1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) := by
      linarith [hfac]
    have hdenpos : (0 : ℝ) < (n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4 := by
      nlinarith [hnR]
    nlinarith [h314, hfac, hden, hden', hmain, hfacpos, hdenpos,
      show (0 : ℝ) ≤ (n:ℝ)^2 by positivity]

/-- For `N ≥ 7`, the angle `π / N` is below `1`. -/
private theorem pi_div_lt_one_of_seven_le {N : ℝ} (hN : (7 : ℝ) ≤ N) : π / N < 1 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  rw [div_lt_one hNpos]
  linarith [pi_lt_d2]

/-- For `N ≥ 7`, the rational lower bound
`(3.14/N) (1 - (3.15/N)² / 6)` lies below `θ - θ³/6` with `θ = π / N`. -/
private theorem sinLowerBound_le_sub_cube (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6) ≤ π / N - (π / N)^3/6 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hπlo : (314 : ℝ)/100 < π := by
    have := pi_gt_d2; norm_num at this ⊢; linarith
  have hπhi : π < (315 : ℝ)/100 := by
    have := pi_lt_d2; norm_num at this ⊢; linarith
  have hθlt1 : θ < 1 := pi_div_lt_one_of_seven_le hN
  have hs0θ : θ - θ^3/6 = θ * (1 - θ^2/6) := by ring
  have hθlo : (314 : ℝ)/100 / N ≤ θ := div_le_div_of_nonneg_right hπlo.le hNpos.le
  have hθhi2 : θ ≤ (315 : ℝ)/100 / N := div_le_div_of_nonneg_right hπhi.le hNpos.le
  have hfac : 1 - θ^2/6 ≥ 1 - ((315 : ℝ)/100 / N)^2 / 6 := by
    nlinarith [hθpos, hθhi2]
  have hfacθ : 0 ≤ 1 - θ^2/6 := by
    have : θ^2 ≤ 1 := by nlinarith [hθpos, hθlt1]
    nlinarith
  have ha : (0 : ℝ) ≤ (314 : ℝ)/100 / N := by positivity
  rw [hs0θ]
  calc ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
      ≤ ((314 : ℝ)/100 / N) * (1 - θ^2/6) := mul_le_mul_of_nonneg_left hfac ha
    _ ≤ θ * (1 - θ^2/6) := mul_le_mul_of_nonneg_right hθlo hfacθ

private theorem cos_sq_bound_of_seven_le (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    cos (π / N) ^ 2 <
      1 - (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hθlt1 : θ < 1 := pi_div_lt_one_of_seven_le hN
  have hs0pos : 0 < θ - θ^3/6 := by
    have : θ^2 < 6 := by nlinarith [hθpos, hθlt1]
    nlinarith [hθpos, this]
  have hsin : θ - θ^3/6 < sin θ := sin_gt_sub_cube hθpos
  set s0 := θ - θ^3/6
  set s0lo := ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
  have hcos2 : cos θ ^ 2 < 1 - s0 ^ 2 := by
    have hsq : s0^2 < sin θ ^ 2 :=
      pow_lt_pow_left₀ hsin hs0pos.le (by norm_num)
    linarith [cos_sq' θ]
  have hfac_s0lo_pos : 0 ≤ 1 - ((315 : ℝ)/100 / N)^2 / 6 := by
    have hle : ((315 : ℝ)/100 / N)^2 / 6 ≤ ((315 : ℝ)/100 / 7)^2 / 6 := by
      have : (315 : ℝ)/100 / N ≤ (315 : ℝ)/100 / 7 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hN
      nlinarith [this, show (0 : ℝ) ≤ 315/100/N by positivity]
    have : ((315 : ℝ)/100 / 7)^2 / 6 < 1 := by norm_num
    linarith
  have hs0_ge : s0 ≥ s0lo := sinLowerBound_le_sub_cube N hN
  have hpos_lo : 0 ≤ s0lo := by positivity
  have hs0sq : s0 ^ 2 ≥ s0lo ^ 2 :=
    pow_le_pow_left₀ hpos_lo hs0_ge 2
  linarith [hcos2, hs0sq]

private theorem one_sub_thr_eq (d : ℕ) (hd : 2 ≤ d) :
    1 - thrCoherenceConstant d =
      (9 * ((d : ℝ) + 1) - 12) /
        (((d : ℝ) + 1) ^ 3 - 2 * ((d : ℝ) + 1) ^ 2 +
          5 * ((d : ℝ) + 1) - 4) := by
  set N := (d : ℝ) + 1
  have hd1 : (d : ℝ) - 1 = N - 2 := by ring
  have hden0 : (N - 2) * (N ^ 2 + 2) + 3 * N ≠ 0 := by
    have : 0 < N - 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  have hthr : thrCoherenceConstant d =
      (N - 2) * (N ^ 2 - 4) / ((N - 2) * (N ^ 2 + 2) + 3 * N) := by
    unfold thrCoherenceConstant; rw [hd1]
  rw [hthr]
  have hD : (N - 2) * (N ^ 2 + 2) + 3 * N =
      N ^ 3 - 2 * N ^ 2 + 5 * N - 4 := by ring
  rw [hD]
  have hden : N ^ 3 - 2 * N ^ 2 + 5 * N - 4 ≠ 0 := by
    rw [← hD]; exact hden0
  rw [one_sub_div hden]
  congr 1
  ring

/-- Weakened lower bound on the square of the Taylor lower bound for `sin (π / N)`. -/
private theorem sq_sinLowerBound_ge (N : ℝ) (hNpos : 0 < N) :
    (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 ≥
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) := by
  have hleft : (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 =
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100 / N)^2 / 6) ^ 2 := by
    rw [mul_pow, div_pow]
  have hsq : (1 - ((315 : ℝ)/100 / N)^2 / 6) ^ 2 ≥
      1 - 2 * (((315 : ℝ)/100 / N)^2 / 6) := by
    nlinarith [sq_nonneg (((315 : ℝ)/100 / N)^2 / 6)]
  have h2u : 2 * (((315 : ℝ)/100 / N)^2 / 6) =
      ((315 : ℝ)/100)^2 / (3 * N ^ 2) := by
    field_simp [hNpos.ne']; ring
  rw [hleft]
  nlinarith [hsq, show (0 : ℝ) ≤ ((314 : ℝ)/100)^2 / N^2 by positivity, h2u]

/-- For `d ≥ 6`, the squared Taylor lower bound for `sin (π / (d + 1))` exceeds
`1 - thrCoherenceConstant d`. -/
private theorem sq_sinLowerBound_gt_one_sub_thr (d : ℕ) (hd : 6 ≤ d) :
    (((314 : ℝ)/100 / ((d : ℝ) + 1)) *
        (1 - ((315 : ℝ)/100 / ((d : ℝ) + 1))^2 / 6)) ^ 2 >
      1 - thrCoherenceConstant d := by
  have hd2 : 2 ≤ d := by omega
  set N := (d : ℝ) + 1
  have hNnat : 7 ≤ d + 1 := by omega
  have hN : (7 : ℝ) ≤ N := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hNpos : 0 < N := by positivity
  set s0lo := (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6))
  have hweak : s0lo ^ 2 ≥
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) :=
    sq_sinLowerBound_ge N hNpos
  have h1mthr := one_sub_thr_eq d hd2
  have hden_pos : 0 < N ^ 3 - 2 * N ^ 2 + 5 * N - 4 := by
    nlinarith [hN, hNpos]
  have hkey := key_poly_nat (d + 1) hNnat
  have hkey' :
      ((314 : ℝ)/100)^2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
          (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) >
        (9 * N - 12) * N ^ 2 := by
    simpa [N] using hkey
  have h1 : 1 - thrCoherenceConstant d =
      (9 * N - 12) / (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) := by
    simpa [N] using h1mthr
  rw [h1, gt_iff_lt]
  have hN2pos : 0 < N ^ 2 := sq_pos_of_pos hNpos
  have hlo :
      ((314 : ℝ)/100)^2 / N ^ 2 *
          (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
          (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) >
        9 * N - 12 := by
    have hL :
        ((314 : ℝ)/100)^2 / N ^ 2 *
            (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
            (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) =
          (((314 : ℝ)/100)^2 *
              (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
              (N ^ 3 - 2 * N ^ 2 + 5 * N - 4)) / N ^ 2 := by ring
    rw [hL, gt_iff_lt, lt_div_iff₀ hN2pos]
    linarith [hkey']
  have hmul :
      9 * N - 12 < s0lo ^ 2 * (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) := by
    nlinarith [hweak, hlo, hden_pos]
  exact (div_lt_iff₀ hden_pos).mpr hmul

private theorem one_lt_coherenceConstantSq_of_six_le (d : ℕ) (hd : 6 ≤ d) :
    1 < coherenceConstantSq d := by
  have hd2 : 2 ≤ d := by omega
  set N := (d : ℝ) + 1
  have hN : (7 : ℝ) ≤ N := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcos_ub := cos_sq_bound_of_seven_le N hN
  set s0lo := ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
  have hcos_lt : cos (π / N) ^ 2 < 1 - s0lo ^ 2 := by
    simpa [s0lo] using hcos_ub
  have hs0_gt : s0lo ^ 2 > 1 - thrCoherenceConstant d :=
    sq_sinLowerBound_gt_one_sub_thr d hd
  have hcos_thr : cos (π / N) ^ 2 < thrCoherenceConstant d := by
    have : 1 - s0lo ^ 2 < thrCoherenceConstant d := by linarith [hs0_gt]
    linarith [hcos_lt]
  exact one_lt_coherenceConstantSq_of_cos_lt_thr d hd2
    (by simpa [N] using hcos_thr)

/-- `C(d)² > 1` for `d ≥ 4`: `d = 4, 5` exactly, `d ≥ 6` by Taylor bounds. -/
theorem one_lt_coherenceConstantSq (d : ℕ) (hd : 4 ≤ d) : 1 < coherenceConstantSq d := by
  match d with
  | 0 | 1 | 2 | 3 => omega
  | 4 => exact one_lt_coherenceConstantSq_four
  | 5 => exact one_lt_coherenceConstantSq_five
  | n + 6 => exact one_lt_coherenceConstantSq_of_six_le (n + 6) (by omega)


/-- `C(d)²` through the largest eigenvalue `λ₁(P_d)` of the path
(`SimpleGraph.largestEigenvalue_pathGraph`): with `λ₁ = 2 cos θ_d`,
`sin² θ_d = 1 - (λ₁ / 2)²`. -/
theorem coherenceConstantSq_eq_largestEigenvalue {d : ℕ} [Nonempty (Fin d)] :
    coherenceConstantSq d =
      2 * ((d : ℝ) - 1) /
          (((d : ℝ) + 1) * ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) *
        (((((d : ℝ) + 1) ^ 2 + 2) / 6) *
          (1 - ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) - 1) := by
  rw [SimpleGraph.largestEigenvalue_pathGraph, coherenceConstantSq, coherenceTheta,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.sin_sq]


/-! ## The maximal-current state -/

/-- The position operator on `Fin d`: the diagonal matrix with entries `1, …, d`. -/
def positionMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => ((i : ℝ) + 1 : ℂ)

/-- The path Hamiltonian `H = -A(P_d)` on `Fin d`. -/
def pathHamiltonian (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  - (SimpleGraph.pathGraph d).adjMatrix ℂ

/-- The maximal-current state of the path: `ψ x = sin (π (x + 1) / (d + 1)) · i ^ x`, the
sine vector `TauCeti.pathSinVec d 1` with the current phase `i ^ x`. -/
def maxCurrentVec (d : ℕ) : Fin d → ℂ :=
  fun x => (TauCeti.pathSinVec d 1 x : ℂ) * Complex.I ^ (x : ℕ)

/-- The standard inner product on `Fin d → ℂ`, linear in the second argument. -/
def innerC {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ x, starRingEnd ℂ (u x) * v x

/-- The squared norm `‖ψ‖²` as a real sum. -/
def normSqC {d : ℕ} (ψ : Fin d → ℂ) : ℝ :=
  ∑ x, ‖ψ x‖ ^ 2

/-- The expectation `⟨ψ, A ψ⟩ / ‖ψ‖²`. -/
def expectC {d : ℕ} (ψ : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  innerC ψ (A *ᵥ ψ) / (normSqC ψ : ℂ)

/-- The variance `Δ_ψA² = ‖(A - ⟨A⟩) ψ‖² / ‖ψ‖²`. -/
def varianceSqC {d : ℕ} (ψ : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  normSqC ((A - expectC ψ A • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) / normSqC ψ

/-- The squared uncertainty ratio `(2 Δ_ψX Δ_ψH / |⟨ψ, [X, H] ψ⟩|)²`, written without
square roots as `4 ΔX² ΔH² / |⟨[X, H]⟩|²`. -/
def uncertaintyRatioSq {d : ℕ} (ψ : Fin d → ℂ)
    (X H : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  4 * varianceSqC ψ X * varianceSqC ψ H / ‖expectC ψ (X * H - H * X)‖ ^ 2

/-- Evaluation of the maximal-current state. -/
theorem maxCurrentVec_apply (d : ℕ) (x : Fin d) :
    maxCurrentVec d x = (Real.sin (π / (d + 1) * ((x : ℝ) + 1)) : ℂ) * Complex.I ^ (x : ℕ) := by
  rw [maxCurrentVec, TauCeti.pathSinVec_apply]
  congr 2
  push_cast
  ring_nf

/-- The sine-square sum of the path: `∑ x, sin² (π (x + 1) / (d + 1)) = (d + 1) / 2`.
Proof: `sin² = (1 - cos (2π (x + 1) / (d + 1))) / 2` and
`∑ k ∈ range (d + 1), cos (2π k / (d + 1)) = 0` as the real part of the geometric sum
of `exp (2πi / (d + 1))`. NO VERIFICADO: nombres `geom_sum_eq`,
`Complex.exp_ofReal_mul_I_re` por comprobar con `#check` (ronda 1 de Claude). -/
theorem sum_sin_sq_path (d : ℕ) (hd : 2 ≤ d) :
    ∑ x : Fin d, Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 = ((d : ℝ) + 1) / 2 := by
  have hcos : ∑ k ∈ Finset.range (d + 1), Real.cos (2 * π * k / ((d : ℝ) + 1)) = 0 := by
    have hζ : (Complex.exp (2 * π * Complex.I / (d + 1))) ≠ 1 := by
      rw [Ne, Complex.exp_eq_one_iff]
      intro h
      obtain ⟨m, hm⟩ := h
      have hI : ((2 * π / ((d : ℝ) + 1) : ℝ) : ℂ) * Complex.I =
          ((2 * π * m : ℝ) : ℂ) * Complex.I := by
        push_cast at hm ⊢
        linear_combination hm
      have hcast : ((2 * π / ((d : ℝ) + 1) : ℝ) : ℂ) = ((2 * π * m : ℝ) : ℂ) :=
        mul_right_cancel₀ Complex.I_ne_zero hI
      have heq : (2 : ℝ) * π / (d + 1) = 2 * π * m := Complex.ofReal_inj.mp hcast
      have hpos : (0 : ℝ) < 2 * π / (d + 1) := by positivity
      have hlt' : 2 * π / ((d : ℝ) + 1) < 2 * π := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
        have hd1 : (1 : ℝ) < (d : ℝ) + 1 := by
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        nlinarith [Real.pi_pos, hd1]
      have hmlo : 1 ≤ m := by
        have h2π : (0 : ℝ) < 2 * π := by positivity
        have h : (0 : ℝ) < (m : ℝ) :=
          (mul_pos_iff_of_pos_left h2π).mp (by rw [← heq]; exact hpos)
        have h0 : 0 < m := by exact_mod_cast h
        omega
      have hmhi : m ≤ 0 := by
        have h : (m : ℝ) < 1 := by
          by_contra hc
          push Not at hc
          have hle : 2 * π ≤ 2 * π * (m : ℝ) := by nlinarith [Real.pi_pos, hc]
          rw [← heq] at hle
          linarith [hlt', hle]
        have h1 : m < 1 := by exact_mod_cast h
        omega
      omega
    have hsum : ∑ k ∈ Finset.range (d + 1),
        (Complex.exp (2 * π * Complex.I / (d + 1))) ^ k = 0 := by
      rw [geom_sum_eq hζ]
      have hpow : (Complex.exp (2 * π * Complex.I / (d + 1))) ^ (d + 1) = 1 := by
        rw [← Complex.exp_natCast_mul]
        push_cast
        have hC : ((d : ℂ) + 1) ≠ 0 := by
          exact_mod_cast (by positivity : ((d : ℝ) + 1) ≠ 0)
        rw [mul_div_cancel₀ _ hC]
        exact Complex.exp_two_pi_mul_I
      rw [hpow]
      simp
    have hterm : ∀ i : ℕ, (Complex.exp (2 * π * Complex.I / (d + 1)) ^ i).re =
        Real.cos (2 * π * (i : ℝ) / ((d : ℝ) + 1)) := by
      intro i
      rw [← Complex.exp_natCast_mul]
      have hshape : (i : ℂ) * (2 * π * Complex.I / (d + 1)) =
          ((2 * π * i / ((d : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hshape, Complex.exp_ofReal_mul_I_re]
    have hre := congrArg Complex.re hsum
    simpa [hterm, Finset.sum_range_succ] using hre
  have hterm : ∀ x : Fin d,
      Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 =
        (1 - Real.cos (2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1))) / 2 := by
    intro x
    rw [show 2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1) =
        2 * (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) by ring, Real.cos_two_mul, Real.sin_sq]
    ring
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hcos' : ∑ x : Fin d, Real.cos (2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1)) = -1 := by
    have hfin : ∑ x : Fin d, Real.cos (2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1)) =
        ∑ k ∈ Finset.range d, Real.cos (2 * π * (k + 1) / ((d : ℝ) + 1)) := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      rw [dite_eq_left (Finset.mem_range.mp hk)]
    rw [hfin]
    have h0 : ∑ k ∈ Finset.range (d + 1), Real.cos (2 * π * k / ((d : ℝ) + 1)) =
        Real.cos 0 + ∑ k ∈ Finset.range d, Real.cos (2 * π * (k + 1) / ((d : ℝ) + 1)) := by
      have h := Finset.sum_range_add_sum_Ico
        (fun k : ℕ => Real.cos (2 * π * k / ((d : ℝ) + 1))) (m := 1) (n := d + 1) (by omega)
      simp only [Finset.sum_range_one, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        Nat.cast_zero, mul_zero, zero_div, Nat.cast_add, Nat.cast_one] at h
      rw [← h]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      ring
    rw [h0, Real.cos_zero] at hcos
    linarith
  rw [hcos']
  simp

/-- The weighted sine-square sum of the path:
`∑ x, (x + 1)² sin² (π (x + 1) / (d + 1))`
`= ((d + 1) / 2) · (((d + 1)² + 2) / 12 - 1 / (2 sin² (π / (d + 1))) + ((d + 1) / 2)²)`.
Proof: `sin² = (1 - cos (2π (x + 1) / (d + 1))) / 2`, the polynomial sum
`∑ k² = d (d + 1) (2d + 1) / 6`, and
`∑ k² cos (2π k / (d + 1))` as the real part of `∑ k² ζ ^ k` for
`ζ = exp (2πi / (d + 1))`, evaluated by differentiating the geometric sum twice at
`ζ ^ (d + 1) = 1`. NO VERIFICADO: la evaluación de `∑ k² ζ ^ k` por comprobar en la
ronda 1 de Claude (paso algebraico estándar, nombres por `#check`). -/
theorem sum_sq_sin_sq_path {d : ℕ} (hd : 2 ≤ d) :
    ∑ x : Fin d, ((x : ℝ) + 1) ^ 2 * Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 =
      ((d : ℝ) + 1) / 2 *
        ((((d : ℝ) + 1) ^ 2 + 2) / 12 -
          1 / (2 * Real.sin (π / ((d : ℝ) + 1)) ^ 2) + (((d : ℝ) + 1) / 2) ^ 2) := by
  have hmem : π / ((d : ℝ) + 1) ∈ Set.Ioo 0 π := by
    constructor
    · positivity
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hN : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hsin : Real.sin (π / ((d : ℝ) + 1)) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo hmem).ne'
  have hcos2 : ∑ k ∈ Finset.range (d + 1), (k : ℝ) ^ 2 *
        Real.cos (2 * π * k / ((d : ℝ) + 1)) =
      -(((d : ℝ) + 1) / 2) * (1 / Real.sin (π / ((d : ℝ) + 1)) ^ 2) +
        ((d : ℝ) + 1) ^ 2 / 2 - ((d : ℝ) + 1) / 2 := by
    -- Real part of `∑ k² ζ^k = (d+1) ζ / (ζ - 1)² - (d+1) / (ζ - 1)` at `ζ^(d+1) = 1`,
    -- using `|ζ - 1|² = 4 sin² (π / (d + 1))`. NO VERIFICADO (ronda 1).
    sorry
  have hterm : ∀ x : Fin d,
      ((x : ℝ) + 1) ^ 2 * Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 =
        (((x : ℝ) + 1) ^ 2 -
          ((x : ℝ) + 1) ^ 2 * Real.cos (2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1))) / 2 := by
    intro x
    rw [show 2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1) =
        2 * (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) by ring, Real.cos_two_mul, Real.sin_sq]
    ring
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hpoly : ∑ x : Fin d, ((x : ℝ) + 1) ^ 2 =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * d + 1) / 6 := by
    clear hd hmem hsin hcos2 hterm
    have huniv : ∀ n : ℕ, ∑ x : Fin n, ((x : ℝ) + 1) ^ 2 =
        ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 := fun n =>
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ 2) n
    rw [huniv d]
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hcos2' : ∑ x : Fin d, ((x : ℝ) + 1) ^ 2 *
        Real.cos (2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1)) =
      -(((d : ℝ) + 1) / 2) * (1 / Real.sin (π / ((d : ℝ) + 1)) ^ 2) +
        ((d : ℝ) + 1) ^ 2 / 2 - ((d : ℝ) + 1) / 2 := by
    have hfin : ∑ x : Fin d, ((x : ℝ) + 1) ^ 2 *
          Real.cos (2 * π * ((x : ℝ) + 1) / ((d : ℝ) + 1)) =
        ∑ k ∈ Finset.range d, (k + 1 : ℝ) ^ 2 *
          Real.cos (2 * π * (k + 1) / ((d : ℝ) + 1)) := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      rw [dite_eq_left (Finset.mem_range.mp hk)]
    rw [hfin]
    have := hcos2
    rw [Finset.sum_range_succ'] at this
    simp at this
    linarith [this]
  rw [hpoly, hcos2']
  field_simp
  ring

/-- The squared norm of the maximal-current state is `(d + 1) / 2`. -/
theorem normSqC_maxCurrentVec (d : ℕ) (hd : 2 ≤ d) :
    normSqC (maxCurrentVec d) = ((d : ℝ) + 1) / 2 := by
  rw [normSqC]
  have hterm : ∀ x : Fin d, ‖maxCurrentVec d x‖ ^ 2 =
      Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 := by
    intro x
    rw [maxCurrentVec_apply]
    simp [Complex.normSq, sq_abs]
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  exact sum_sin_sq_path d hd

/-- The position expectation of the maximal-current state is `(d + 1) / 2`, by the
symmetry `x ↦ d - 1 - x` of the sine weights. -/
theorem expectC_positionMatrix_maxCurrentVec {d : ℕ} (hd : 2 ≤ d) :
    expectC (maxCurrentVec d) (positionMatrix d) = (((d : ℝ) + 1) / 2 : ℂ) := by
  -- `⟨ψ, X ψ⟩ = ∑ (x + 1) sin² (π (x + 1) / (d + 1))` and the pairing `x ↔ d - 1 - x`
  -- (`Fin.rev`) gives `2 ⟨ψ, X ψ⟩ = (d + 1) ‖ψ‖²`. NO VERIFICADO (ronda 1).
  sorry

/-- The position variance of the maximal-current state:
`ΔX² = ((d + 1)² + 2) / 12 - 1 / (2 sin² (π / (d + 1)))`. -/
theorem varianceSqC_positionMatrix_maxCurrentVec {d : ℕ} (hd : 2 ≤ d) :
    varianceSqC (maxCurrentVec d) (positionMatrix d) =
      (((d : ℝ) + 1) ^ 2 + 2) / 12 - 1 / (2 * Real.sin (π / ((d : ℝ) + 1)) ^ 2) := by
  have ha : expectC (maxCurrentVec d) (positionMatrix d) = (((d : ℝ) + 1) / 2 : ℂ) :=
    expectC_positionMatrix_maxCurrentVec hd
  have hnorm : normSqC (maxCurrentVec d) = ((d : ℝ) + 1) / 2 := normSqC_maxCurrentVec d hd
  have hterm : ∀ x : Fin d,
      ‖(((positionMatrix d - expectC (maxCurrentVec d) (positionMatrix d) •
          (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ maxCurrentVec d) x)‖ ^ 2 =
        (((x : ℝ) + 1) - ((d : ℝ) + 1) / 2) ^ 2 *
          Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 := by
    intro x
    rw [ha]
    simp [positionMatrix, Matrix.mulVec, Matrix.diagonal, maxCurrentVec_apply,
      Complex.normSq, sq_abs]
    ring_nf
    simp [sq_abs]
  rw [varianceSqC, normSqC, Finset.sum_congr rfl fun x _ => hterm x]
  have hS1 : ∑ x : Fin d, ((x : ℝ) + 1) *
        Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 =
      ((d : ℝ) + 1) / 2 * (((d : ℝ) + 1) / 2) := by
    -- First moment: pairing `x ↔ d - 1 - x` (`Fin.rev`) against `sum_sin_sq_path`.
    -- NO VERIFICADO (ronda 1).
    sorry
  have hexp : ∀ x : Fin d,
      (((x : ℝ) + 1) - ((d : ℝ) + 1) / 2) ^ 2 *
          Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 =
        ((x : ℝ) + 1) ^ 2 * Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 -
          ((d : ℝ) + 1) * (((x : ℝ) + 1) *
            Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2) +
          (((d : ℝ) + 1) / 2) ^ 2 *
            Real.sin (π / ((d : ℝ) + 1) * ((x : ℝ) + 1)) ^ 2 := by
    intro x
    ring
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_sin_sq_path hd, hS1, sum_sin_sq_path d hd, hnorm]
  field_simp
  ring

/-- The Hamiltonian expectation of the maximal-current state vanishes: the two neighbor
contributions cancel pairwise. -/
theorem expectC_pathHamiltonian_maxCurrentVec {d : ℕ} (hd : 2 ≤ d) :
    expectC (maxCurrentVec d) (pathHamiltonian d) = 0 := by
  -- `⟨ψ, A ψ⟩ = i ∑ sin_x (sin_{x+1} - sin_{x-1}) = 0` by reindexing. NO VERIFICADO.
  sorry

/-- The Hamiltonian variance of the maximal-current state:
`ΔH² = 4 (d - 1) / (d + 1) · sin² (π / (d + 1))`, from
`(A ψ) x = i ^ (x + 1) · 2 cos (π (x + 1) / (d + 1)) sin (π / (d + 1))` and
`∑ cos² (π (x + 1) / (d + 1)) = (d - 1) / 2`. -/
theorem varianceSqC_pathHamiltonian_maxCurrentVec {d : ℕ} (hd : 2 ≤ d) :
    varianceSqC (maxCurrentVec d) (pathHamiltonian d) =
      4 * ((d : ℝ) - 1) / ((d : ℝ) + 1) * Real.sin (π / ((d : ℝ) + 1)) ^ 2 := by
  -- Neighbor computation via `SimpleGraph.adjMatrix_pathGraph_mulVec_pathSinVec` phases.
  -- NO VERIFICADO (ronda 1).
  sorry

/-- The commutator expectation of the maximal-current state has modulus
`2 cos (π / (d + 1)) = λ₁(P_d)`: `[X, A]` is supported on edges with entries `±1`, and
the expectation telescopes to `2 cos θ_d · ‖ψ‖²`. -/
theorem norm_expectC_commutator_maxCurrentVec {d : ℕ} (hd : 2 ≤ d) :
    ‖expectC (maxCurrentVec d)
      (positionMatrix d * pathHamiltonian d - pathHamiltonian d * positionMatrix d)‖ =
      2 * Real.cos (π / ((d : ℝ) + 1)) := by
  -- Entrywise commutator sum; the modulus is `λ₁(P_d)` by
  -- `SimpleGraph.largestEigenvalue_pathGraph`. NO VERIFICADO (ronda 1).
  sorry

/-- **The squared uncertainty ratio of the maximal-current state is `C(d)²`** for
`2 ≤ d`: `(2 ΔX ΔH / |⟨[X, H]⟩|)² = coherenceConstantSq d`, from the two variances and
the commutator expectation. -/
theorem uncertaintyRatioSq_maxCurrentVec {d : ℕ} (hd : 2 ≤ d) :
    uncertaintyRatioSq (maxCurrentVec d) (positionMatrix d) (pathHamiltonian d) =
      coherenceConstantSq d := by
  have hcos : (0 : ℝ) < Real.cos (π / ((d : ℝ) + 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · positivity
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hN : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hmem : π / ((d : ℝ) + 1) ∈ Set.Ioo 0 π := by
    constructor
    · positivity
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hN : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hsin : Real.sin (π / ((d : ℝ) + 1)) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo hmem).ne'
  rw [uncertaintyRatioSq, varianceSqC_positionMatrix_maxCurrentVec hd,
    varianceSqC_pathHamiltonian_maxCurrentVec hd,
    norm_expectC_commutator_maxCurrentVec hd, coherenceConstantSq, coherenceTheta]
  field_simp
  ring

/-- Saturation at `d = 2`: the uncertainty ratio of the maximal-current state is `1`. -/
theorem uncertaintyRatioSq_maxCurrentVec_two :
    uncertaintyRatioSq (maxCurrentVec 2) (positionMatrix 2) (pathHamiltonian 2) = 1 := by
  rw [uncertaintyRatioSq_maxCurrentVec (by norm_num), coherenceConstantSq_two]

/-- Saturation at `d = 3`: the uncertainty ratio of the maximal-current state is `1`. -/
theorem uncertaintyRatioSq_maxCurrentVec_three :
    uncertaintyRatioSq (maxCurrentVec 3) (positionMatrix 3) (pathHamiltonian 3) = 1 := by
  rw [uncertaintyRatioSq_maxCurrentVec (by norm_num), coherenceConstantSq_three]

/-- Non-saturation from `d = 4` on: the uncertainty ratio of the maximal-current state
exceeds `1`. -/
theorem one_lt_uncertaintyRatioSq_maxCurrentVec {d : ℕ} (hd : 4 ≤ d) :
    1 < uncertaintyRatioSq (maxCurrentVec d) (positionMatrix d) (pathHamiltonian d) := by
  rw [uncertaintyRatioSq_maxCurrentVec (by omega)]
  exact one_lt_coherenceConstantSq d hd

/-- **No imaginary proportionality from `d = 4` on.** If
`(X - ⟨X⟩) ψ = i μ (H - ⟨H⟩) ψ` held for some real `μ`, then
`ΔX² = μ² ΔH²` and `|⟨[X, H]⟩| = 2 |μ| ΔH²`, forcing the uncertainty ratio to be `1`,
against `one_lt_uncertaintyRatioSq_maxCurrentVec`. This is the finite-dimensional
failure of the equality case for the position–Hamiltonian pair on the path. -/
theorem not_exists_imag_proportionality_maxCurrentVec {d : ℕ} (hd : 4 ≤ d) :
    ¬ ∃ μ : ℝ,
      (positionMatrix d - expectC (maxCurrentVec d) (positionMatrix d) •
          (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ maxCurrentVec d =
        (Complex.I * μ) • ((pathHamiltonian d -
          expectC (maxCurrentVec d) (pathHamiltonian d) •
            (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ maxCurrentVec d) := by
  -- From proportionality, `innerC` of the two centered vectors is `-i μ ‖(H - b) ψ‖²`;
  -- its imaginary part is `⟨[X, H]⟩ / 2` for Hermitian `X, H` (finite sum manipulation),
  -- giving ratio `1`. NO VERIFICADO (ronda 1).
  sorry

end TauCeti.Coherence
