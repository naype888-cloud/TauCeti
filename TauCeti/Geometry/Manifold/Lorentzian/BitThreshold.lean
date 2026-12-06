/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.CoherenceConstant
public import TauCeti.Geometry.Manifold.Lorentzian.HorizonCost

/-!

# Dimensional Bit Threshold (`d ≥ 4`)

The positivity defect `CM d = CoherenceConstantSq d - 1` vanishes at `d = 2, 3` and is strictly
positive for `d ≥ 4`. When the gate `0 < CM d` is open and `bitArea ≤ A`, at least one bit is
available on the boundary.

-/

@[expose] public noncomputable section

namespace NRS3QuantumInformation.BitThreshold

open TauCeti.Coherence NRS3QuantumInformation.HorizonCost

/-- Positivity defect `C_M(d) = C_N(d)² - 1`. -/
def CM (d : ℕ) : ℝ := CoherenceConstantSq d - 1

/-- Number of bits available on a boundary of area `A`. -/
def bitsAvailable (G hbar c : ℝ) (d : ℕ) (A : ℝ) : ℕ :=
  if 0 < CM d then ⌊A / bitArea G hbar c⌋₊ else 0

theorem CM_two : CM 2 = 0 := by
  rw [CM, CoherenceConstantSq_two]
  norm_num

theorem CM_three : CM 3 = 0 := by
  rw [CM, CoherenceConstantSq_three]
  norm_num

theorem CM_pos_of_four_le {d : ℕ} (hd : 4 ≤ d) : 0 < CM d := by
  rw [CM]
  linarith [one_lt_CoherenceConstantSq d hd]

/-- The gate `0 < CM d` is open iff `4 ≤ d` (for `2 ≤ d`). -/
theorem gate_iff {d : ℕ} (hd : 2 ≤ d) : 0 < CM d ↔ 4 ≤ d := by
  refine ⟨fun h => ?_, CM_pos_of_four_le⟩
  by_contra hlt
  have : d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl
  · rw [CM_two] at h
    exact lt_irrefl _ h
  · rw [CM_three] at h
    exact lt_irrefl _ h

theorem bitArea_pos {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c) :
    0 < bitArea G hbar c := by
  have _hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bitArea planckLen2
  positivity

/-- One bit is available iff `4 ≤ d` and `bitArea G hbar c ≤ A` (for `2 ≤ d`). -/
theorem one_le_bitsAvailable_iff {G hbar c : ℝ} (hG : 0 < G) (hhb : 0 < hbar) (hc : 0 < c)
    {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    1 ≤ bitsAvailable G hbar c d A ↔ 4 ≤ d ∧ bitArea G hbar c ≤ A := by
  have hb := bitArea_pos hG hhb hc
  unfold bitsAvailable
  by_cases hg : 0 < CM d
  · simp only [hg, ↓reduceIte, Nat.one_le_floor_iff, one_le_div hb]
    exact ⟨fun h => ⟨(gate_iff hd).mp hg, h⟩, fun h => h.2⟩
  · simp only [hg, ↓reduceIte]
    constructor
    · intro h
      omega
    · intro h
      exact absurd (CM_pos_of_four_le h.1) hg

end NRS3QuantumInformation.BitThreshold
