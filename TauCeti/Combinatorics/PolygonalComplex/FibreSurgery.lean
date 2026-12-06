/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.CoherenceConstant

/-!

# The fibre mass by cases: the classification and the suture

## i. Overview

The squared mass of the transverse fibre in lattice units is `massSq d = CoherenceConstantSq d - 1`.
For `d = 2, 3`, the fibre is saturated (`massSq d = 0`, luminal). For `d ≥ 4`, `massSq d > 0`.
The suture `massFn L d` glues `1/4` at `d = 3` and `massSq d / L²` for `d ≥ 4`, with a positive
floor `min (1/4) (massSq 4 / L²)` independent of `d`.

## ii. Key results

- `FibreSurgery.massSq` : `CoherenceConstantSq d - 1`.
- `FibreSurgery.massSq_pos` : `0 < massSq d` for `d ≥ 4`.
- `FibreSurgery.caseI_massSq`, `FibreSurgery.case_split` : the classification.
- `FibreSurgery.massFn_floor_pos` : `0 < min (1 / 4) (massSq 4 / L ^ 2)` for `L > 0`.

-/

open TauCeti.Coherence

namespace FibreSurgery

/-- The squared mass of the fibre in lattice units: `C_N(d)² - 1`. -/
@[expose]
public noncomputable def massSq (d : ℕ) : ℝ := CoherenceConstantSq d - 1

/-- For `d ≥ 4` the fibre is not saturated: its squared mass is positive. -/
public theorem massSq_pos {d : ℕ} (hd : 4 ≤ d) : 0 < massSq d := by
  unfold massSq
  linarith [one_lt_CoherenceConstantSq d hd]

/-- For `d ≥ 4`, `CoherenceConstantSq d = (CoherenceConstant d) ^ 2`. -/
public lemma sq_eq_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    CoherenceConstantSq d = CoherenceConstant d ^ 2 := by
  unfold CoherenceConstant
  rw [Real.sq_sqrt]
  linarith [one_lt_CoherenceConstantSq d hd]

/-- The squared mass in the Szegő limit: `π²/3 - 3`. -/
@[expose]
public noncomputable def massSqInf : ℝ := Real.pi ^ 2 / 3 - 3

/-- **The classification**: a fibre of at least two positions is saturated (`d = 2, 3`) or not
(`d ≥ 4`). -/
public theorem case_split {d : ℕ} (hd : 2 ≤ d) : (d = 2 ∨ d = 3) ∨ 4 ≤ d := by omega

/-- **Case I**: for `d = 2, 3` the squared mass vanishes: the fibre is saturated, luminal. -/
public theorem caseI_massSq {d : ℕ} (hd : d = 2 ∨ d = 3) : massSq d = 0 := by
  unfold massSq
  rcases hd with rfl | rfl
  · rw [CoherenceConstantSq_two]
    norm_num
  · rw [CoherenceConstantSq_three]
    norm_num

/-- The glued mass: `1/4` for the ring of three positions and `massSq d / L²` for `d ≥ 4`. -/
@[expose]
public noncomputable def massFn (L : ℝ) (d : ℕ) : ℝ :=
  if d = 3 then 1 / 4 else massSq d / L ^ 2

/-- The floor of the suture is positive. -/
public theorem massFn_floor_pos {L : ℝ} (hL : 0 < L) : 0 < min (1 / 4) (massSq 4 / L ^ 2) := by
  refine lt_min (by norm_num) ?_
  exact div_pos (massSq_pos (le_refl 4)) (by positivity)

end FibreSurgery
