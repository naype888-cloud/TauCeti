/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.BoundaryBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Cosmological Constant and Boundary Bits

The Bekenstein entropy `S = N · log 2` of a boundary with `N` bits fixes the effective
cosmological constant `Λ = 3 π / (ℓ² N log 2)`.

-/

@[expose] public noncomputable section

namespace NRS3Bekenstein

open Real HorizonBit

/-- The cosmological constant determined by `N` boundary bits: `3 π / (ℓ² S)`. -/
def cosmologicalConstantBits (N : ℕ) (ℓ : ℝ) : ℝ :=
  3 * π / (ℓ ^ 2 * boundaryBitsEntropy N)

theorem cosmologicalConstantBits_eq (N : ℕ) (ℓ : ℝ) :
    cosmologicalConstantBits N ℓ =
      3 * π / (ℓ ^ 2 * ((N : ℝ) * Real.log 2)) := rfl

/-- Strict positivity of the cosmological constant (`Λ > 0`). -/
theorem cosmologicalConstantBits_pos {N : ℕ} (hN : 1 ≤ N) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    0 < cosmologicalConstantBits N ℓ := by
  unfold cosmologicalConstantBits
  have htop : (0 : ℝ) < 3 * π := by positivity
  have hbot : (0 : ℝ) < ℓ ^ 2 * boundaryBitsEntropy N :=
    mul_pos (sq_pos_of_ne_zero hℓ) (boundaryBitsEntropy_pos hN)
  exact div_pos htop hbot

/-- The de Sitter horizon area `12 π / Λ` matches identically the boundary area `N · a²`. -/
theorem horizonArea_cosmologicalConstantBits {N : ℕ} (hN : 1 ≤ N) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    12 * π / cosmologicalConstantBits N ℓ = boundaryArea ℓ N := by
  rw [cosmologicalConstantBits_eq]
  unfold boundaryArea bitAreaOfLength
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have _hℓ2 : ℓ ^ 2 ≠ 0 := (sq_pos_of_ne_zero hℓ).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  field_simp
  ring

end NRS3Bekenstein
