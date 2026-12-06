/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Unruh

/-!

# The Clausius relation on a local light sheet

On a local light sheet, the Clausius relation `δQ = T δS` with the Unruh temperature and an area
law `δS = η δA` is the equation `R_kk = (2π / η) T_kk`.

## ii. Key results

- `LightSheet.areaChange_eq` : the area changes by `R_kk A λ₀² / 2`.
- `LightSheet.heat_eq` : the heat is `κ T_kk A λ₀² / 2`.
- `LightSheet.clausius_iff` : the Clausius relation holds exactly when `R_kk = (2π / η) T_kk`.
- `LightSheet.eight_pi` : with `η = 1 / (4 ℓ²)`, `R_kk = 8π ℓ² T_kk`.

-/

@[expose] public section

namespace LightSheet

open intervalIntegral

/-- The change of the area of a light sheet stationary at `λ = 0`, from `λ₀` to `0`, with
expansion `θ(λ) = - R_kk λ`: `δA = ∫_{λ₀}^{0} θ A dλ`. -/
noncomputable def areaChange (Rkk A l₀ : ℝ) : ℝ := ∫ l in l₀..0, (- Rkk * l) * A

/-- The heat that crosses a light sheet, from `λ₀` to `0`, for the boost Killing field
`- κ λ k` of surface gravity `κ`: `δQ = ∫_{λ₀}^{0} κ (- λ) T_kk A dλ`. -/
noncomputable def heat (κ Tkk A l₀ : ℝ) : ℝ := ∫ l in l₀..0, κ * (- l) * Tkk * A

variable {Rkk Tkk A κ η l₀ : ℝ}

/-- The area of a light sheet changes by `R_kk A λ₀² / 2`. -/
lemma areaChange_eq (Rkk A l₀ : ℝ) : areaChange Rkk A l₀ = Rkk * A * l₀ ^ 2 / 2 := by
  have h : ∀ l : ℝ, (- Rkk * l) * A = (- Rkk * A) * l := fun l => by ring
  unfold areaChange
  rw [funext h, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The heat that crosses a light sheet is `κ T_kk A λ₀² / 2`. -/
lemma heat_eq (κ Tkk A l₀ : ℝ) : heat κ Tkk A l₀ = κ * Tkk * A * l₀ ^ 2 / 2 := by
  have h : ∀ l : ℝ, κ * (- l) * Tkk * A = (- (κ * Tkk * A)) * l := fun l => by ring
  unfold heat
  rw [funext h, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The Clausius relation `δQ = T δS` on a light sheet, with the Unruh temperature of the boost
and the area law `δS = η δA`. -/
def Clausius (η κ Rkk Tkk A l₀ : ℝ) : Prop :=
  heat κ Tkk A l₀ = Rindler.unruhTemperature κ * (η * areaChange Rkk A l₀)

/-- **The Clausius relation is the equation `R_kk = (2π / η) T_kk`**. -/
lemma clausius_iff (hκ : κ ≠ 0) (hA : A ≠ 0) (hl : l₀ ≠ 0) (hη : η ≠ 0) :
    Clausius η κ Rkk Tkk A l₀ ↔ Rkk = 2 * Real.pi / η * Tkk := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have _hl2 : l₀ ^ 2 ≠ 0 := pow_ne_zero 2 hl
  simp only [Clausius, heat_eq, areaChange_eq, Rindler.unruhTemperature]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp

/-- **Einstein's coupling**: with the area law `η = 1 / (4 ℓ²)`, `R_kk = 8π ℓ² T_kk`. -/
lemma eight_pi {ℓ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hA : A ≠ 0) (hl : l₀ ≠ 0) :
    Clausius (1 / (4 * ℓ ^ 2)) κ Rkk Tkk A l₀ ↔ Rkk = 8 * Real.pi * ℓ ^ 2 * Tkk := by
  have hη : (1 / (4 * ℓ ^ 2) : ℝ) ≠ 0 := by positivity
  rw [clausius_iff hκ hA hl hη]
  constructor <;> intro h <;> rw [h] <;> field_simp <;> ring

end LightSheet
