/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# The coherence constant: its Szegő limit and the positivity of the gap

The coherence constant `C_N(d)`, in closed form in `π/(d+1)`, and its gap
`geometricGap d = C_N(d) − 1`.

Here `d` is the number of positions, and every system in the family is finite. The same constant
governs each axis of a cube with `d` positions per side. The limit `d → ∞` means `d` large: a
limit of finite systems, never an infinite or unbounded system at `d = ∞`.

1. **Positivity** (`geometricGap_pos_of_four_le`): `geometricGap d > 0` for `d ≥ 4`; `d = 4, 5`
   in closed form, `d ≥ 6` by certified Taylor bounds and `Real.pi_gt_d2`, `Real.pi_lt_d2`.
2. **Szegő limit** (`tendsto_CoherenceConstant`): `C_N(d) → C_N^∞ = √(π²/3 − 2)` along
   `atTop`, a limit of the finite spaces, not a space at `d = ∞` (`deltaInf_is_limit`);
   `deltaInf = C_N^∞ − 1 > 0` since `π > 3`.

## Main results

- `TauCeti.Coherence.tendsto_CoherenceConstant` : `C_N(d) → √(π²/3 − 2)`.
- `TauCeti.Coherence.deltaInf_pos` : `δ_∞ > 0`.
- `TauCeti.Coherence.geometricGap_pos_of_four_le` : `C_N(d) > 1` for `d ≥ 4`.
-/

@[expose] public noncomputable section

open Real
open Filter
open scoped Topology

namespace TauCeti.Coherence

/-! ## Closed form and limit -/

/-- `N = d + 1` as a real number. -/
noncomputable def Nreal (d : ℕ) : ℝ := (d : ℝ) + 1

/-- The fundamental angle `θ_d = π/(d+1)`. -/
noncomputable def theta (d : ℕ) : ℝ := π / Nreal d

/-- `C_N(d)²` in closed form. -/
noncomputable def CoherenceConstantSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (Nreal d * Real.cos (theta d) ^ 2) *
    (((Nreal d ^ 2 + 2) / 6) * Real.sin (theta d) ^ 2 - 1)

/-- The coherence constant `C_N(d)`. -/
noncomputable def CoherenceConstant (d : ℕ) : ℝ := Real.sqrt (CoherenceConstantSq d)

/-- The Szegő limit `C_N^∞ = √(π²/3 − 2)`. -/
noncomputable def CoherenceConstantInf : ℝ := Real.sqrt (π ^ 2 / 3 - 2)

/-- The geometric gap `δ(d) = C_N(d) − 1`. -/
noncomputable def geometricGap (d : ℕ) : ℝ := CoherenceConstant d - 1

/-- The asymptotic gap `δ_∞ = C_N^∞ − 1`. -/
noncomputable def deltaInf : ℝ := CoherenceConstantInf - 1

/-- The leading term of the Szegő expansion. -/
noncomputable def deltaSzegoPrincipal (d : ℕ) : ℝ :=
  deltaInf - CoherenceConstantInf / Nreal d

theorem CoherenceConstantSq_closed_form (d : ℕ) :
    CoherenceConstantSq d =
      2 * ((d : ℝ) - 1) / (Nreal d * Real.cos (theta d) ^ 2) *
        (((Nreal d ^ 2 + 2) / 6) * Real.sin (theta d) ^ 2 - 1) := rfl

/-- The closed form through `sinc`, without the apparent singularity. -/
theorem CoherenceConstantSq_sinc_form (d : ℕ) :
    CoherenceConstantSq d =
      2 * (1 - 2 / Nreal d) / Real.cos (theta d) ^ 2 *
        ((π ^ 2 * Real.sinc (theta d) ^ 2 +
          2 * Real.sin (theta d) ^ 2) / 6 - 1) := by
  have hN : Nreal d ≠ 0 := by
    unfold Nreal
    positivity
  have ht : theta d ≠ 0 := by
    unfold theta
    exact div_ne_zero Real.pi_ne_zero hN
  rw [CoherenceConstantSq, Real.sinc_of_ne_zero ht]
  unfold theta Nreal
  field_simp
  ring

theorem Nreal_tendsto_atTop : Tendsto Nreal atTop atTop := by
  unfold Nreal
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem theta_tendsto_zero : Tendsto theta atTop (𝓝 0) := by
  unfold theta
  exact Nreal_tendsto_atTop.const_div_atTop π

private theorem CoherenceConstantSq_sinc_tendsto :
    Tendsto
      (fun d : ℕ =>
        2 * (1 - 2 / Nreal d) / Real.cos (theta d) ^ 2 *
          ((π ^ 2 * Real.sinc (theta d) ^ 2 +
            2 * Real.sin (theta d) ^ 2) / 6 - 1))
      atTop (𝓝 (π ^ 2 / 3 - 2)) := by
  have hratio : Tendsto (fun d : ℕ => 1 - 2 / Nreal d) atTop (𝓝 1) := by
    convert tendsto_const_nhds.sub
      (Nreal_tendsto_atTop.const_div_atTop 2) using 1
    norm_num
  have hcos : Tendsto
      (fun d : ℕ => Real.cos (theta d) ^ 2) atTop (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt.tendsto.comp theta_tendsto_zero).pow 2
  have hsinc : Tendsto
      (fun d : ℕ => Real.sinc (theta d) ^ 2) atTop (𝓝 1) := by
    simpa [Real.sinc_zero] using
      (Real.continuous_sinc.continuousAt.tendsto.comp theta_tendsto_zero).pow 2
  have hsin : Tendsto
      (fun d : ℕ => Real.sin (theta d) ^ 2) atTop (𝓝 0) := by
    simpa [Real.sin_zero] using
      (Real.continuous_sin.continuousAt.tendsto.comp theta_tendsto_zero).pow 2
  have hbracket : Tendsto
      (fun d : ℕ =>
        (π ^ 2 * Real.sinc (theta d) ^ 2 +
          2 * Real.sin (theta d) ^ 2) / 6 - 1)
      atTop (𝓝 (π ^ 2 / 6 - 1)) := by
    convert ((tendsto_const_nhds.mul hsinc).add
      (tendsto_const_nhds.mul hsin)).div_const 6 |>.sub_const 1 using 1
    ring_nf
  have hfactor : Tendsto
      (fun d : ℕ => 2 * (1 - 2 / Nreal d) / Real.cos (theta d) ^ 2)
      atTop (𝓝 2) := by
    have htworatio : Tendsto
        (fun d : ℕ => (2 : ℝ) * (1 - 2 / Nreal d))
        atTop (𝓝 ((2 : ℝ) * 1)) :=
      tendsto_const_nhds.mul hratio
    convert htworatio.div hcos (by norm_num : (1 : ℝ) ≠ 0) using 1
    ext d
    simp
  convert hfactor.mul hbracket using 1
  · ext d
    ring_nf

/-- **Szegő, squared form.** `C_N(d)² → (π² − 6)/3`. -/
theorem tendsto_CoherenceConstantSq :
    Tendsto CoherenceConstantSq atTop (𝓝 (π ^ 2 / 3 - 2)) := by
  apply CoherenceConstantSq_sinc_tendsto.congr'
  filter_upwards with d
  exact (CoherenceConstantSq_sinc_form d).symm

/-- **Szegő limit.** `C_N(d) → C_N^∞ = √((π² − 6)/3)`. -/
theorem tendsto_CoherenceConstant : Tendsto CoherenceConstant atTop (𝓝 CoherenceConstantInf) :=
    by
  unfold CoherenceConstant CoherenceConstantInf
  exact Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_CoherenceConstantSq

/-- The Szegő limit of `C_N`, under its citation name. -/
theorem szego_limit_CoherenceConstant : Tendsto CoherenceConstant atTop (𝓝
    CoherenceConstantInf) :=
  tendsto_CoherenceConstant

/-- The geometric gap converges to `δ_∞`. -/
theorem tendsto_geometricGap :
    Tendsto geometricGap atTop (𝓝 deltaInf) := by
  unfold geometricGap deltaInf
  exact tendsto_CoherenceConstant.sub_const 1

/-- `δ_∞ > 0`, since `π > 3`. -/
theorem deltaInf_pos : 0 < deltaInf := by
  unfold deltaInf CoherenceConstantInf
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hx : (1 : ℝ) < π ^ 2 / 3 - 2 := by
    nlinarith [Real.pi_pos]
  have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hx
  rw [Real.sqrt_one] at hs
  linarith

/-- `δ_∞` is a limit of finite gaps, not the gap of a space: the gaps converge to
`δ_∞ = C_N^∞ − 1 > 0`. -/
theorem deltaInf_is_limit :
    Tendsto geometricGap atTop (𝓝 deltaInf) ∧ deltaInf = CoherenceConstantInf - 1 ∧ 0 < deltaInf :=
  ⟨tendsto_geometricGap, rfl, deltaInf_pos⟩

theorem CoherenceConstantInf_pos : 0 < CoherenceConstantInf := by
  have h := deltaInf_pos
  unfold deltaInf at h
  linarith

/-- The leading term `δ_∞ − C_N^∞/(d+1)` is strictly increasing. -/
theorem deltaSzegoPrincipal_strictMono : StrictMono deltaSzegoPrincipal := by
  intro a b hab
  have hNa : 0 < Nreal a := by
    unfold Nreal
    positivity
  have hNlt : Nreal a < Nreal b := by
    have habr : (a : ℝ) < b := by exact_mod_cast hab
    unfold Nreal
    linarith
  have hinv : 1 / Nreal b < 1 / Nreal a :=
    one_div_lt_one_div_of_lt hNa hNlt
  unfold deltaSzegoPrincipal
  have hmul := mul_lt_mul_of_pos_left hinv CoherenceConstantInf_pos
  simpa [div_eq_mul_inv] using sub_lt_sub_left hmul deltaInf

/-! ## Positivity of the gap for `d ≥ 4`

Niven closes saturation at `d ∈ {2, 3}` (`D7`). Here that becomes `1 < C_N(d)` for
`d ≥ 4`: `d = 4, 5` in closed form, `d ≥ 6` by certified Taylor bounds. -/

/-! ## Consequence: `δ(d) > 0` for `d ≥ 4`

Certified Taylor bounds for sine and cosine, with `Real.pi_gt_d2`, `Real.pi_lt_d2` and rational
arithmetic only. -/

theorem CoherenceConstantSq_two : CoherenceConstantSq 2 = 1 := by
  simp only [CoherenceConstantSq, Nreal, theta, Nat.cast_ofNat]
  rw [show (2 : ℝ)+1 = 3 by norm_num, show (2 : ℝ)-1 = 1 by norm_num]
  rw [cos_pi_div_three, sin_pi_div_three]
  have h3 : (√3)^2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√3 / 2)^2 = (3 : ℝ)/4 := by rw [div_pow, h3]; norm_num
  simp [hs]; norm_num

theorem CoherenceConstantSq_three : CoherenceConstantSq 3 = 1 := by
  simp only [CoherenceConstantSq, Nreal, theta, Nat.cast_ofNat]
  rw [show (3 : ℝ)+1 = 4 by norm_num, show (3 : ℝ)-1 = 2 by norm_num]
  rw [cos_pi_div_four, sin_pi_div_four]
  have h2 : (√2)^2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√2 / 2)^2 = (2 : ℝ)/4 := by rw [div_pow, h2]; norm_num
  simp [hs]; norm_num

theorem CoherenceConstantSq_four_eq : CoherenceConstantSq 4 = (99 - 42 * √5) / 5 := by
  simp only [CoherenceConstantSq, Nreal, theta, Nat.cast_ofNat]
  rw [show (4 : ℝ)+1 = 5 by norm_num, show (4 : ℝ)-1 = 3 by norm_num]
  have hc0 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs5 : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hcos2 : cos (π / 5)^2 = (3 + √5) / 8 := by
    rw [hc0]; ring_nf; simp [hs5]; ring
  have hsin2 : sin (π / 5)^2 = (5 - √5) / 8 := by
    have : sin (π / 5)^2 = 1 - cos (π / 5)^2 := by
      rw [← sin_sq_add_cos_sq (π / 5)]; ring
    rw [this, hcos2]; ring
  rw [hcos2, hsin2]
  ring_nf; field_simp; ring_nf; simp [hs5]; ring

theorem one_lt_CoherenceConstantSq_four : 1 < CoherenceConstantSq 4 := by
  rw [CoherenceConstantSq_four_eq]
  have h5 : (0 : ℝ) < 5 := by norm_num
  rw [one_lt_div h5]
  have h : √5 < (47 : ℝ) / 21 := by
    rw [sqrt_lt (by norm_num : (0 : ℝ) ≤ 5) (by positivity)]; norm_num
  have hs : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  nlinarith [hs, h, sqrt_nonneg 5]

theorem CoherenceConstantSq_five : CoherenceConstantSq 5 = (28 : ℝ)/27 := by
  simp only [CoherenceConstantSq, Nreal, theta, Nat.cast_ofNat]
  rw [show (5 : ℝ)+1 = 6 by norm_num, show (5 : ℝ)-1 = 4 by norm_num]
  rw [cos_pi_div_six, sin_pi_div_six]
  have h3 : (√3)^2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hc : (√3 / 2)^2 = (3 : ℝ)/4 := by rw [div_pow, h3]; norm_num
  simp [hc]; norm_num

theorem one_lt_CoherenceConstantSq_five : 1 < CoherenceConstantSq 5 := by
  rw [CoherenceConstantSq_five]; norm_num

noncomputable def thrCoherenceConstant (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 - 4) /
    (((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 + 2) + 3 * ((d : ℝ) + 1))

theorem CoherenceConstantSq_eq_cos_form (d : ℕ) (hd : 2 ≤ d)
    (hcos_ne : cos (π / ((d : ℝ) + 1)) ≠ 0) :
    CoherenceConstantSq d =
      ((d : ℝ) - 1) / (3 * ((d : ℝ) + 1) * cos (π / ((d : ℝ) + 1)) ^ 2) *
        ((((d : ℝ) + 1) ^ 2 - 4) -
          (((d : ℝ) + 1) ^ 2 + 2) * cos (π / ((d : ℝ) + 1)) ^ 2) := by
  set N := (d : ℝ) + 1
  set c := cos (π / N) ^ 2
  have hs : sin (π / N) ^ 2 = 1 - c := by
    have := sin_sq_add_cos_sq (π / N)
    simp only [c] at *; linarith
  have hcos_ne' : cos (π / N) ≠ 0 := by simpa [N] using hcos_ne
  simp only [CoherenceConstantSq, Nreal, theta]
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

theorem one_lt_CoherenceConstantSq_of_cos_lt_thr
    (d : ℕ) (hd : 2 ≤ d)
    (hthr : cos (π / ((d : ℝ) + 1)) ^ 2 < thrCoherenceConstant d) :
    1 < CoherenceConstantSq d := by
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
  have hform : CoherenceConstantSq d =
      ((d : ℝ) - 1) / (3 * N * c) * ((N ^ 2 - 4) - (N ^ 2 + 2) * c) := by
    have hne : cos (π / ((d : ℝ) + 1)) ≠ 0 := hcos_pos.ne'
    simpa [N, c] using CoherenceConstantSq_eq_cos_form d hd hne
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

theorem key_poly_nat (n : ℕ) (hn : 7 ≤ n) :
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

/-- For `N ≥ 7`, the rational lower bound
`(3.14/N) (1 - (3.15/N)² / 6)` lies below `θ - θ³/6` with `θ = π / N`. -/
theorem sinLowerBound_le_sub_cube (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6) ≤ π / N - (π / N)^3/6 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hπlo : (314 : ℝ)/100 < π := by
    have := pi_gt_d2; norm_num at this ⊢; linarith
  have hπhi : π < (315 : ℝ)/100 := by
    have := pi_lt_d2; norm_num at this ⊢; linarith
  have hθlt1 : θ < 1 := by
    have hθle : θ ≤ π / 7 := by
      rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ)<7)]
      nlinarith [pi_pos, hN]
    have h1 : π / 7 < (315 : ℝ)/100 / 7 :=
      div_lt_div_of_pos_right hπhi (by norm_num)
    have h2 : ((315 : ℝ)/100 / 7) < 1 := by norm_num
    exact lt_of_le_of_lt hθle (lt_trans h1 h2)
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

theorem cos_sq_bound_of_seven_le (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    cos (π / N) ^ 2 <
      1 - (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hθlt : θ < π / 2 := by
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ)<2)]
    nlinarith [pi_pos, hN]
  have hπlo : (314 : ℝ)/100 < π := by
    have := pi_gt_d2; norm_num at this ⊢; linarith
  have hπhi : π < (315 : ℝ)/100 := by
    have := pi_lt_d2; norm_num at this ⊢; linarith
  have hθle : θ ≤ π / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ)<7)]
    nlinarith [pi_pos, hN]
  have hθlt1 : θ < 1 := by
    have h1 : π / 7 < (315 : ℝ)/100 / 7 :=
      div_lt_div_of_pos_right hπhi (by norm_num)
    have h2 : ((315 : ℝ)/100 / 7) < 1 := by norm_num
    exact lt_of_le_of_lt hθle (lt_trans h1 h2)
  have hs0pos : 0 < θ - θ^3/6 := by
    have : θ^2 < 6 := by nlinarith [hθpos, hθlt1]
    nlinarith [hθpos, this]
  have hsin : θ - θ^3/6 < sin θ := sin_gt_sub_cube hθpos
  set s0 := θ - θ^3/6
  set s0lo := ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
  have hcos2 : cos θ ^ 2 < 1 - s0 ^ 2 := by
    have hsq : s0^2 < sin θ ^ 2 :=
      pow_lt_pow_left₀ hsin hs0pos.le (by norm_num)
    have : cos θ ^ 2 = 1 - sin θ ^ 2 := by
      rw [← sin_sq_add_cos_sq θ]; ring
    linarith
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

theorem one_sub_thr_eq (d : ℕ) (hd : 2 ≤ d) :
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
theorem sq_sinLowerBound_ge (N : ℝ) (hNpos : 0 < N) :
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
theorem sq_sinLowerBound_gt_one_sub_thr (d : ℕ) (hd : 6 ≤ d) :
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

theorem one_lt_CoherenceConstantSq_of_six_le (d : ℕ) (hd : 6 ≤ d) : 1 < CoherenceConstantSq d := by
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
  exact one_lt_CoherenceConstantSq_of_cos_lt_thr d hd2
    (by simpa [N] using hcos_thr)

/-- `C_N(d)² > 1` for `d ≥ 4`: `d = 4, 5` exactly, `d ≥ 6` by Taylor bounds. -/
theorem one_lt_CoherenceConstantSq (d : ℕ) (hd : 4 ≤ d) : 1 < CoherenceConstantSq d := by
  match d with
  | 0 | 1 | 2 | 3 => omega
  | 4 => exact one_lt_CoherenceConstantSq_four
  | 5 => exact one_lt_CoherenceConstantSq_five
  | n + 6 => exact one_lt_CoherenceConstantSq_of_six_le (n + 6) (by omega)

theorem one_lt_CoherenceConstant_of_four_le (d : ℕ) (hd : 4 ≤ d) : 1 < CoherenceConstant d := by
  rw [CoherenceConstant, ← sqrt_one]
  exact sqrt_lt_sqrt (by norm_num) (one_lt_CoherenceConstantSq d hd)

/-- **Positivity of the gap.** `δ(d) > 0` for `d ≥ 4`. -/
theorem geometricGap_pos_of_four_le (d : ℕ) (hd : 4 ≤ d) : 0 < geometricGap d := by
  unfold geometricGap
  linarith [one_lt_CoherenceConstant_of_four_le d hd]

/-! ## Monotonicity from four positions on

Adapted from `PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/LongChainMonotonicity`
(leanprover-community/physlib#1735, same author), restated on the closed form of this file. In the
angle `x = π / (d + 1)`, `C_N(d)²` is `angleForm x`, whose derivative is negative on
`0 < x ≤ π / 5`. The sign follows from Taylor bounds for `sin` and `cos`, the bounds
`3.141592 < π < 3.141593`, and a Bernstein certificate for one polynomial of degree twelve.
-/

/-! ### Taylor bounds -/

private lemma cos_le_taylor {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv (t : ℝ) : deriv f t = -t + t ^ 3 / 6 + Real.sin t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [hderiv]
    nlinarith [Real.sin_ge_sub_cube ht.le]
  have h := hmono (by simp) hx hx
  simp only [f, Real.cos_zero] at h
  linarith

private lemma sin_le_taylor {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv (t : ℝ) : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [hderiv]
    linarith [cos_le_taylor ht.le]
  have h := hmono (by simp) hx hx
  simp only [f, Real.sin_zero] at h
  linarith

/-! ### A polynomial certificate -/

/-- The remainder of the derivative: a polynomial in `x` and `p = π`, of degree three in `p`. -/
private noncomputable def remainder (x p : ℝ) : ℝ :=
  (5 * x ^ 12 - 180 * x ^ 10 + 1880 * x ^ 8 - 7552 * x ^ 6 + 6720 * x ^ 4 + 34560 * x ^ 2 +
      69120) +
    (-384 * x ^ 5 + 7680 * x ^ 3 - 46080 * x) * p +
    (-160 * x ^ 6 + 2048 * x ^ 4 - 5760 * x ^ 2 - 11520) * p ^ 2 +
    (160 * x ^ 5 - 2144 * x ^ 3 + 7680 * x) * p ^ 3

/-- The remainder with `π` replaced by rational bounds, `3.141592` in the terms of degree one and
two in `p` and `3.141593` in the term of degree three, is negative on `0 ≤ x ≤ 1571 / 2500`:
all thirteen Bernstein coefficients are negative. -/
private lemma bound_poly_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1571 / 2500) :
    (5 * x ^ 12 - 180 * x ^ 10 + 1880 * x ^ 8 - 7552 * x ^ 6 + 6720 * x ^ 4 + 34560 * x ^ 2 +
        69120) +
      (-384 * x ^ 5 + 7680 * x ^ 3 - 46080 * x) * (3141592 / 1000000) +
      (-160 * x ^ 6 + 2048 * x ^ 4 - 5760 * x ^ 2 - 11520) * (3141592 / 1000000) ^ 2 +
      (160 * x ^ 5 - 2144 * x ^ 3 + 7680 * x) * (3141593 / 1000000) ^ 3 < 0 := by
  let u : ℝ := 2500 / 1571 * x
  have hu0 : 0 ≤ u := by positivity
  have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
  have hb0 : 0 ≤ u ^ 0 * (1 - u) ^ 12 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb1 : 0 ≤ u ^ 1 * (1 - u) ^ 11 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb2 : 0 ≤ u ^ 2 * (1 - u) ^ 10 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb3 : 0 ≤ u ^ 3 * (1 - u) ^ 9 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb4 : 0 ≤ u ^ 4 * (1 - u) ^ 8 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb5 : 0 ≤ u ^ 5 * (1 - u) ^ 7 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb6 : 0 ≤ u ^ 6 * (1 - u) ^ 6 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb7 : 0 ≤ u ^ 7 * (1 - u) ^ 5 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb8 : 0 ≤ u ^ 8 * (1 - u) ^ 4 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb9 : 0 ≤ u ^ 9 * (1 - u) ^ 3 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb10 : 0 ≤ u ^ 10 * (1 - u) ^ 2 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb11 : 0 ≤ u ^ 11 * (1 - u) ^ 1 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  have hb12 : 0 ≤ u ^ 12 * (1 - u) ^ 0 := mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu1 _)
  dsimp only [u] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 ⊢
  ring_nf at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 ⊢
  linarith [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12]

/-- The remainder `P(x, π)` of the derivative is negative for `0 ≤ x ≤ 1571 / 2500`. -/
private lemma remainder_neg {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1571 / 2500)
    (hp0 : 3141592 / 1000000 ≤ p) (hp1 : p ≤ 3141593 / 1000000) :
    remainder x p < 0 := by
  unfold remainder
  have hx2 : x ^ 2 ≤ 1 / 2 := by nlinarith
  have hB : -384 * x ^ 5 + 7680 * x ^ 3 - 46080 * x ≤ 0 := by nlinarith [sq_nonneg (x ^ 2)]
  have hC : -160 * x ^ 6 + 2048 * x ^ 4 - 5760 * x ^ 2 - 11520 ≤ 0 := by
    nlinarith [sq_nonneg (x ^ 2), pow_nonneg hx0 6]
  have hD : 0 ≤ 160 * x ^ 5 - 2144 * x ^ 3 + 7680 * x := by
    nlinarith [sq_nonneg (x ^ 2), pow_nonneg hx0 5, pow_nonneg hx0 3]
  have h1 := mul_le_mul_of_nonpos_left hp0 hB
  have h2 := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by norm_num) hp0 2) hC
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hp1 3) hD
  linarith [bound_poly_neg hx0 hx1]

/-! ### The closed form in the angle -/

/-- The closed form of `C_N(d)²` in the angle `x = π / (d + 1)`. -/
private noncomputable def angleForm (x : ℝ) : ℝ :=
  ((π ^ 2 / x ^ 2 - 2 * π / x - 4 + 8 * x / π) / 3) * Real.tan x ^ 2 - 2 + 4 * x / π

private theorem CoherenceConstantSq_eq_angleForm {d : ℕ} (hd : 2 ≤ d) :
    CoherenceConstantSq d = angleForm (theta d) := by
  have hN : (3 : ℝ) ≤ Nreal d := by
    unfold Nreal; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hN0 : Nreal d ≠ 0 := by positivity
  have hx : theta d ≠ 0 := div_ne_zero Real.pi_ne_zero hN0
  have hcos : Real.cos (theta d) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · linarith [Real.pi_pos, show 0 < theta d from div_pos Real.pi_pos (by positivity)]
    · rw [theta, div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) two_pos]
      linarith
  rw [CoherenceConstantSq_sinc_form, angleForm, Real.sinc_of_ne_zero hx, Real.tan_eq_sin_div_cos]
  have h2 : 2 / Nreal d = 2 * theta d / π := by rw [theta]; field_simp
  rw [h2]
  simp only [div_pow, Real.sin_sq]
  field_simp
  ring

private lemma hasDerivAt_angleForm {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    HasDerivAt angleForm
      (((-2 * Real.pi ^ 2 / x ^ 3 + 2 * Real.pi / x ^ 2 + 8 / Real.pi) * Real.sin x ^ 2 *
          Real.cos x + 2 * (Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 + 8 * x / Real.pi) *
          Real.sin x + 12 / Real.pi * Real.cos x ^ 3) / (3 * Real.cos x ^ 3)) x := by
  unfold angleForm
  have da := (hasDerivAt_const x (Real.pi ^ 2)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)
  have db := (hasDerivAt_const x (2 * Real.pi)).div (hasDerivAt_id x) hx
  have dd := ((hasDerivAt_const x (8 : ℝ)).mul (hasDerivAt_id x)).div_const Real.pi
  have de := ((hasDerivAt_const x (4 : ℝ)).mul (hasDerivAt_id x)).div_const Real.pi
  have h := (((((da.sub db).sub (hasDerivAt_const x (4 : ℝ))).add dd).div_const 3).mul
    ((Real.hasDerivAt_tan hcos).pow 2)).sub (hasDerivAt_const x (2 : ℝ)) |>.add de
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply]
  field_simp
  rw [show Real.sin x = Real.tan x * Real.cos x by rw [Real.tan_eq_sin_div_cos]; field_simp]
  ring

/-- The coefficient `π²/x² − 2π/x − 4 + 8x/π` of `tan² x` in `3 angleForm x` is positive on
`0 < x ≤ 1571/2500`. -/
private theorem angleForm_coeff_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1571 / 2500) :
    0 < Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 + 8 * x / Real.pi := by
  have hpL : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  rw [show Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 + 8 * x / Real.pi =
    (Real.pi ^ 3 - 2 * Real.pi ^ 2 * x - 4 * Real.pi * x ^ 2 + 8 * x ^ 3) / (x ^ 2 * Real.pi) by
      field_simp]
  apply div_pos _ (by positivity)
  nlinarith [mul_pos hx0 Real.pi_pos, sq_nonneg x]

/-- The derivative `−2π²/x³ + 2π/x² + 8/π` of that coefficient is negative on
`0 < x ≤ 1571/2500`. -/
private theorem angleForm_coeff_deriv_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1571 / 2500) :
    -2 * Real.pi ^ 2 / x ^ 3 + 2 * Real.pi / x ^ 2 + 8 / Real.pi < 0 := by
  have hpL : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  rw [show -2 * Real.pi ^ 2 / x ^ 3 + 2 * Real.pi / x ^ 2 + 8 / Real.pi =
    (-2 * Real.pi ^ 3 + 2 * Real.pi ^ 2 * x + 8 * x ^ 3) / (x ^ 3 * Real.pi) by field_simp]
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith [mul_pos hx0 Real.pi_pos, sq_nonneg x]

private lemma deriv_angleForm_neg {x : ℝ} (hx0 : 0 < x) (hx5 : x ≤ Real.pi / 5) :
    deriv angleForm x < 0 := by
  have hpL : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hpU : Real.pi ≤ 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  have hx1 : x ≤ 1571 / 2500 := by linarith
  have hcospos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx2 : x ^ 2 < 6 := by nlinarith
  have hsin0 : 0 < x - x ^ 3 / 6 := by nlinarith [mul_pos hx0 (show 0 < 6 - x ^ 2 by linarith)]
  have hcl0 : 0 < 1 - x ^ 2 / 2 := by nlinarith
  set q := Real.pi ^ 2 / x ^ 2 - 2 * Real.pi / x - 4 + 8 * x / Real.pi with hq
  set qp := -2 * Real.pi ^ 2 / x ^ 3 + 2 * Real.pi / x ^ 2 + 8 / Real.pi with hqp
  have hqpos : 0 < q := hq ▸ angleForm_coeff_pos hx0 hx1
  have hqpneg : qp < 0 := hqp ▸ angleForm_coeff_deriv_neg hx0 hx1
  have hsl := Real.sin_ge_sub_cube hx0.le
  have hsu := sin_le_taylor hx0.le
  have hcl : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hcu := cos_le_taylor hx0.le
  have hprod : (x - x ^ 3 / 6) ^ 2 * (1 - x ^ 2 / 2) ≤ Real.sin x ^ 2 * Real.cos x :=
    mul_le_mul (pow_le_pow_left₀ hsin0.le hsl 2) hcl hcl0.le (sq_nonneg _)
  have hupper : qp * (Real.sin x ^ 2 * Real.cos x) + 2 * q * Real.sin x +
      12 / Real.pi * Real.cos x ^ 3 ≤ qp * ((x - x ^ 3 / 6) ^ 2 * (1 - x ^ 2 / 2)) +
        2 * q * (x - x ^ 3 / 6 + x ^ 5 / 120) +
        12 / Real.pi * (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3 := by
    have h1 := mul_le_mul_of_nonpos_left hprod hqpneg.le
    have h2 := mul_le_mul_of_nonneg_left hsu (by positivity : 0 ≤ 2 * q)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcospos.le hcu 3)
      (by positivity : 0 ≤ 12 / Real.pi)
    linarith
  have hrem : Real.pi * (qp * ((x - x ^ 3 / 6) ^ 2 * (1 - x ^ 2 / 2)) +
      2 * q * (x - x ^ 3 / 6 + x ^ 5 / 120) + 12 / Real.pi * (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3) =
      remainder x Real.pi / 5760 := by
    rw [hq, hqp, remainder]
    field_simp
    ring
  have hneg := remainder_neg hx0.le hx1 hpL hpU
  have hnum : qp * (Real.sin x ^ 2 * Real.cos x) + 2 * q * Real.sin x +
      12 / Real.pi * Real.cos x ^ 3 < 0 := by
    refine hupper.trans_lt (neg_of_mul_neg_right ?_ Real.pi_pos.le)
    rw [hrem]
    linarith
  rw [(hasDerivAt_angleForm hx0.ne' hcospos.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  rw [← hq, ← hqp]
  linarith

private lemma angleForm_strictAntiOn : StrictAntiOn angleForm (Set.Ioc 0 (Real.pi / 5)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 5)) (fun x hx => ?_) fun x hx => ?_
  · have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    exact (hasDerivAt_angleForm hx.1.ne' hcos.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    exact deriv_angleForm_neg hx.1 hx.2.le

/-- **Monotonicity.** From four positions on, `C_N(d)²` strictly increases with `d`. -/
theorem CoherenceConstantSq_strictMonoOn : StrictMonoOn CoherenceConstantSq (Set.Ici 4) := by
  intro a ha b hb hab
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast (show 4 ≤ a from ha)
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast (show 4 ≤ b from hb)
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  rw [CoherenceConstantSq_eq_angleForm (by simp at ha; omega),
    CoherenceConstantSq_eq_angleForm (by simp at hb; omega)]
  have hθ (d : ℕ) (hd : (4 : ℝ) ≤ d) : theta d ∈ Set.Ioc 0 (π / 5) := by
    refine ⟨div_pos Real.pi_pos (by unfold Nreal; positivity), ?_⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by unfold Nreal; linarith)
  refine angleForm_strictAntiOn (hθ b hb') (hθ a ha') ?_
  exact div_lt_div_of_pos_left Real.pi_pos (by unfold Nreal; positivity)
    (by unfold Nreal; linarith)

/-- **Monotonicity.** From four positions on, `C_N(d)` strictly increases with `d`. -/
theorem CoherenceConstant_strictMonoOn : StrictMonoOn CoherenceConstant (Set.Ici 4) := by
  intro a ha b hb hab
  have h := CoherenceConstantSq_strictMonoOn ha hb hab
  have h0 : 0 ≤ CoherenceConstantSq a :=
    (one_lt_CoherenceConstantSq a (by simpa using ha)).le.trans' zero_le_one
  exact Real.sqrt_lt_sqrt h0 h

/-- From four positions on, `C_N(d)` stays strictly below its limit `C_N^∞ = √(π²/3 − 2)`. -/
theorem CoherenceConstant_lt_CoherenceConstantInf {d : ℕ} (hd : 4 ≤ d) :
    CoherenceConstant d < CoherenceConstantInf := by
  have hle : CoherenceConstant (d + 1) ≤ CoherenceConstantInf := by
    refine ge_of_tendsto tendsto_CoherenceConstant ?_
    filter_upwards [eventually_ge_atTop (d + 1)] with m hm
    exact CoherenceConstant_strictMonoOn.monotoneOn (by simp; omega) (by simp; omega) hm
  exact (CoherenceConstant_strictMonoOn (by simpa using hd) (by simp; omega)
    (Nat.lt_succ_self d)).trans_le hle

/-- **Saturation happens exactly at two and three positions.** For `d ≥ 2`, `C_N(d)² = 1` if and
only if `d ≤ 3`; from four positions on the relation is strict. -/
theorem CoherenceConstantSq_eq_one_iff {d : ℕ} (hd : 2 ≤ d) :
    CoherenceConstantSq d = 1 ↔ d ≤ 3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h4
    exact (one_lt_CoherenceConstantSq d (by omega)).ne' h
  · interval_cases d
    · exact CoherenceConstantSq_two
    · exact CoherenceConstantSq_three

/-- **The gap is uniform, with the exact constant `C_N(4) − 1`.** For every `d ≥ 4`,
`geometricGap 4 ≤ geometricGap d`: the gap never falls below its value at four positions, not even
in the limit `d → ∞`. -/
theorem geometricGap_four_le {d : ℕ} (hd : 4 ≤ d) : geometricGap 4 ≤ geometricGap d := by
  unfold geometricGap
  linarith [CoherenceConstant_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl)
    (show d ∈ Set.Ici 4 from hd) hd]

/-- **The relation never returns to saturation.** There is one `δ > 0`, namely
`geometricGap 4 = C_N(4) − 1`, with `δ ≤ geometricGap d` for every `d ≥ 4`. -/
theorem exists_pos_forall_le_geometricGap :
    ∃ δ > 0, ∀ d, 4 ≤ d → δ ≤ geometricGap d :=
  ⟨geometricGap 4, geometricGap_pos_of_four_le 4 le_rfl, fun _ hd => geometricGap_four_le hd⟩

end TauCeti.Coherence
