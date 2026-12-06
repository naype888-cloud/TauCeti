/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Order.Filter.AtTopBot.Ring

/-!

# Open Cube ↔ Sphere of Diameter `n → ∞`

For a 2-sphere of diameter `n` (`R = n / 2`), geodesic curvature `2 / n` and Gaussian curvature
`4 / n²` tend to `0` as `n → ∞`, while the chord step `n * sin (a / n)` converges to `a`.

-/

@[expose] public noncomputable section

namespace OpenCubeSphereDiameter

open Filter Topology

/-- Geodesic curvature `2 / n` of the sphere of diameter `n`. -/
def sphereGeodesicCurvature (n : ℕ) : ℝ := 2 / (n : ℝ)

/-- Gaussian curvature `4 / n²` of the sphere of diameter `n`. -/
def sphereGaussianCurvature (n : ℕ) : ℝ := 4 / (n : ℝ) ^ 2

/-- Chord step `n * sin (a / n)` on the sphere of diameter `n`. -/
def sphereChordStep (n : ℕ) (a : ℝ) : ℝ := (n : ℝ) * Real.sin (a / (n : ℝ))

theorem tendsto_sphereGeodesicCurvature :
    Tendsto sphereGeodesicCurvature atTop (nhds 0) := by
  unfold sphereGeodesicCurvature
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem tendsto_sphereGaussianCurvature :
    Tendsto sphereGaussianCurvature atTop (nhds 0) := by
  unfold sphereGaussianCurvature
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hsq

theorem tendsto_sphereChordStep (a : ℝ) :
    Tendsto (fun n : ℕ => sphereChordStep n a) atTop (nhds a) := by
  by_cases ha : a = 0
  · subst ha
    simp [sphereChordStep]
  · have h_inv : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h_deriv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have h_slope :
        Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have h := h_deriv.tendsto_slope_zero
      simpa [slope_def_field, sub_zero, Real.sin_zero, div_eq_mul_inv, mul_comm] using h
    have h_ne : ∀ᶠ n : ℕ in atTop, a / (n : ℝ) ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_ne_zero ha (Nat.cast_ne_zero.mpr hn.ne')
    have h_within : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_inv h_ne
    have h_ratio :
        Tendsto (fun n : ℕ => Real.sin (a / (n : ℝ)) / (a / (n : ℝ))) atTop (nhds 1) :=
      h_slope.comp h_within
    have h_mul :
        Tendsto (fun n : ℕ => a * (Real.sin (a / (n : ℝ)) / (a / (n : ℝ)))) atTop (nhds (a * 1)) :=
      tendsto_const_nhds.mul h_ratio
    rw [mul_one] at h_mul
    refine h_mul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold sphereChordStep
    field_simp [ha, hn0]

end OpenCubeSphereDiameter
