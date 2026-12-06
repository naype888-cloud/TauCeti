/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Horizon Bit Energy and Landauer–Clausius Cost

For constants `k_B, G, hbar, c > 0` and Hubble parameter `H > 0`:
- `bitArea G hbar c = 4 ℓ_P² log 2` with `ℓ_P² = G hbar / c³`.
- `bhEntropy kB G hbar c (bitArea G hbar c) = k_B log 2`.
- `erase_bit_costs_horizonBitEnergy` : erasing one bit costs at least `H c³ a₀ / (8 π G)`.

-/

@[expose] public noncomputable section

namespace NRS3QuantumInformation.HorizonCost

def planckLen2 (G hbar c : ℝ) : ℝ := G * hbar / c ^ 3
def bitArea (G hbar c : ℝ) : ℝ := 4 * planckLen2 G hbar c * Real.log 2
def bhEntropy (kB G hbar c A : ℝ) : ℝ := kB * c ^ 3 * A / (4 * G * hbar)
def tGH (kB hbar H : ℝ) : ℝ := hbar * H / (2 * Real.pi * kB)
def horizonBitEnergy (G hbar c H : ℝ) : ℝ :=
  H * c ^ 3 / (8 * Real.pi * G) * bitArea G hbar c

theorem bhEntropy_bitArea {kB G hbar c : ℝ} (_hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar)
    (hc : 0 < c) : bhEntropy kB G hbar c (bitArea G hbar c) = kB * Real.log 2 := by
  unfold bhEntropy bitArea planckLen2
  field_simp

theorem tGH_pos {kB hbar H : ℝ} (hkB : 0 < kB) (hhb : 0 < hbar) (hH : 0 < H) :
    0 < tGH kB hbar H := by
  unfold tGH
  positivity

theorem horizonBitEnergy_pos {G hbar c H : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    (hH : 0 < H) : 0 < horizonBitEnergy G hbar c H := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold horizonBitEnergy bitArea planckLen2
  positivity

/-- `k_B · T_GH · log 2 = H c³ a₀ / (8 π G)`. -/
theorem chain_eq {kB G hbar c H : ℝ} (hkB : 0 < kB) (hG : 0 < G) (hhb : 0 < hbar)
    (hc : 0 < c) : kB * tGH kB hbar H * Real.log 2 = horizonBitEnergy G hbar c H := by
  unfold tGH horizonBitEnergy bitArea planckLen2
  field_simp
  ring

/-- Erasing one horizon bit costs at least `H c³ a₀ / (8 π G)`. -/
theorem erase_bit_costs_horizonBitEnergy {kB G hbar c H Q : ℝ} (hkB : 0 < kB) (hG : 0 < G)
    (hhb : 0 < hbar) (hc : 0 < c)
    (hQ : tGH kB hbar H * bhEntropy kB G hbar c (bitArea G hbar c) ≤ Q) :
    horizonBitEnergy G hbar c H ≤ Q := by
  rw [bhEntropy_bitArea hkB hG hhb hc] at hQ
  have := chain_eq (H := H) hkB hG hhb hc
  linarith

end NRS3QuantumInformation.HorizonCost
