/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Clausius

/-!

# The Clausius relation with the area law of the cube

## i. Overview

A cut of the cube is crossed by `N` steps; each step has area `a²` and carries one bit, entropy
`log 2`. So `A = N a²`, `S = N log 2`, and the area law holds exactly with
`η_bit = log 2 / a²`.

`LightSheet.clausius_iff` turns the Clausius relation with any `η` into `R_kk = (2π / η) T_kk`.
With `η_bit` the coupling is `2π a² / log 2`, and it is Einstein's `8π ℓ²` exactly when
`a² = 4 ℓ² log 2`, the bit of area of Bekenstein and Mukhanov. The entropy per unit area is no
longer an input: it is fixed by the step of the cube.

The Clausius relation `δQ = T δS` itself stays the hypothesis of Jacobson's argument; this file
fixes its coefficient, it does not derive it.

## ii. Key results

- `LightSheet.entropy_eq_bitEta_mul_area` : `N log 2 = η_bit · (N a²)`.
- `LightSheet.clausius_bitEta_iff` : Clausius with `η_bit` is `R_kk = (2π a² / log 2) T_kk`.
- `LightSheet.coupling_eq_eight_pi_iff` : `2π a² / log 2 = 8π ℓ²` iff `a² = 4 ℓ² log 2`.
- `LightSheet.clausius_bitEta_eight_pi` : with `a² = 4 ℓ² log 2`, `R_kk = 8π ℓ² T_kk`.

## iii. Table of contents

- A. The entropy per unit area of the cube
- B. The coupling fixed by the bit

## iv. References

- T. Jacobson, *Thermodynamics of spacetime: the Einstein equation of state*,
  Phys. Rev. Lett. 75 (1995) 1260, arXiv:gr-qc/9504004.

-/

@[expose] public section

namespace LightSheet

open Real

/-!

## A. The entropy per unit area of the cube

-/

/-- The entropy per unit area of the cube: one bit `log 2` per step of area `a²`. -/
noncomputable def bitEta (a : ℝ) : ℝ := Real.log 2 / a ^ 2

/-- The area law of the cube is exact: `N` steps of area `a²` carry `N log 2 = η_bit · N a²`. -/
theorem entropy_eq_bitEta_mul_area {a : ℝ} (ha : a ≠ 0) (N : ℝ) :
    N * Real.log 2 = bitEta a * (N * a ^ 2) := by
  unfold bitEta
  field_simp

lemma bitEta_ne_zero {a : ℝ} (ha : a ≠ 0) : bitEta a ≠ 0 :=
  div_ne_zero (Real.log_pos one_lt_two).ne' (pow_ne_zero 2 ha)

/-!

## B. The coupling fixed by the bit

-/

/-- **Clausius with the area law of the cube** is `R_kk = (2π a² / log 2) T_kk`. -/
theorem clausius_bitEta_iff {a κ Rkk Tkk A l₀ : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0) (hA : A ≠ 0)
    (hl : l₀ ≠ 0) :
    Clausius (bitEta a) κ Rkk Tkk A l₀ ↔ Rkk = 2 * π * a ^ 2 / Real.log 2 * Tkk := by
  rw [clausius_iff hκ hA hl (bitEta_ne_zero ha), bitEta, div_div_eq_mul_div]

/-- **The bit fixes Einstein's coupling**: `2π a² / log 2 = 8π ℓ²` iff `a² = 4 ℓ² log 2`. -/
theorem coupling_eq_eight_pi_iff (a ℓ : ℝ) :
    2 * π * a ^ 2 / Real.log 2 = 8 * π * ℓ ^ 2 ↔ a ^ 2 = 4 * ℓ ^ 2 * Real.log 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [div_eq_iff hlog]
  constructor
  · intro h
    have h' : (2 * π) * a ^ 2 = (2 * π) * (4 * ℓ ^ 2 * Real.log 2) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h'
  · intro h
    rw [h]
    ring

/-- **Einstein's equation on the light cone from the bit of the cube.** With the bit area
`a² = 4 ℓ² log 2`, the Clausius relation with `η_bit` is `R_kk = 8π ℓ² T_kk`. -/
theorem clausius_bitEta_eight_pi {a ℓ κ Rkk Tkk A l₀ : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hA : A ≠ 0) (hl : l₀ ≠ 0) (hbit : a ^ 2 = 4 * ℓ ^ 2 * Real.log 2) :
    Clausius (bitEta a) κ Rkk Tkk A l₀ ↔ Rkk = 8 * π * ℓ ^ 2 * Tkk := by
  rw [clausius_bitEta_iff ha hκ hA hl, (coupling_eq_eight_pi_iff a ℓ).mpr hbit]

end LightSheet
