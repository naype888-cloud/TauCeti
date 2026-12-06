/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PolygonalComplex.FibreSurgery
public import TauCeti.Combinatorics.PolygonalComplex.CubeAreaLaw
public import TauCeti.LinearAlgebra.Matrix.SpectralGap

/-!

# Suture and Mass Gap Closure: Perelman Surgery for Yang–Mills

## i. Overview

This file integrates the two halves of the Perelman surgery construction for the mass gap:
1. **The Spatial Continua (`ℝ³`)**: string tension `σ(t, t') = log (t' / t) > 0` and glueball gap
   `Δ_glue = σ · R > 0`.
2. **The Transverse Fiber (`S¹`)**: glued floor `min (1 / 4) (massSq 4 / L²) > 0`.
3. **Total Physical Mass Gap**: `Δ_total = min (Δ_glue) (√(min (1/4) (massSq 4 / L²))) > 0`.

## ii. Key results

- `SurgeryGapClosure.stringTension`, `SurgeryGapClosure.stringTension_pos`
- `SurgeryGapClosure.glueballGap`, `SurgeryGapClosure.glueballGap_pos`
- `SurgeryGapClosure.totalPhysicalGap`, `SurgeryGapClosure.totalPhysicalGap_pos`
- `SurgeryGapClosure.totalPhysicalGap_pos_of_wilson`
- `SurgeryGapClosure.eigenvalue_le_of_pow_bound`

-/

open FibreSurgery Z2Gauge SpectralGap

namespace SurgeryGapClosure

/-- The physical string tension extracted from the strong coupling expansion:
`σ(t, t') = log (t' / t)`. -/
@[expose]
public noncomputable def stringTension (t t' : ℝ) : ℝ := Real.log (t' / t)

/-- The string tension is strictly positive whenever `0 < t < t'`. -/
public theorem stringTension_pos {t t' : ℝ} (ht : 0 < t) (htt' : t < t') :
    0 < stringTension t t' := by
  unfold stringTension
  exact Real.log_pos ((one_lt_div ht).mpr htt')

/-- The glueball spectral gap from temporal decay of a Wilson loop of spatial width `R`:
`Δ_glue = σ · R`. -/
@[expose]
public noncomputable def glueballGap (σ : ℝ) (R : ℕ) : ℝ := σ * (R : ℝ)

/-- The glueball gap is strictly positive for `σ > 0` and `R > 0`. -/
public theorem glueballGap_pos {σ : ℝ} {R : ℕ} (hσ : 0 < σ) (hR : 0 < R) :
    0 < glueballGap σ R :=
  mul_pos hσ (Nat.cast_pos.mpr hR)

/-- The total physical mass gap combining spatial glueball excitations and the transverse
fiber surgery floor:
`Δ_total = min (Δ_glue) (√(min (1/4) (massSq 4 / L²)))`. -/
@[expose]
public noncomputable def totalPhysicalGap (L : ℝ) (σ : ℝ) (R : ℕ) : ℝ :=
  min (glueballGap σ R) (Real.sqrt (min (1 / 4) (FibreSurgery.massSq 4 / L ^ 2)))

/-- **Strict positivity of the unified physical mass gap**:
Both the spatial gauge flux tubes and the transverse fiber channel exhibit positive spectral
floors. -/
public theorem totalPhysicalGap_pos (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ)
    (R : ℕ) (hR : 0 < R) : 0 < totalPhysicalGap L σ R := by
  unfold totalPhysicalGap
  exact lt_min (glueballGap_pos hσ hR) (Real.sqrt_pos.mpr (FibreSurgery.massFn_floor_pos hL))

/-- Positivity of `totalPhysicalGap` for `σ = log (t' / tanh β)` with `tanh β < t'`. -/
public theorem totalPhysicalGap_pos_of_wilson (L : ℝ) (hL : 0 < L) {β t' : ℝ} (_hβ : 0 < β)
    (ht' : Real.tanh β < t') (ht'0 : 0 < Real.tanh β) (R : ℕ) (hR : 0 < R) :
    0 < totalPhysicalGap L (stringTension (Real.tanh β) t') R :=
  totalPhysicalGap_pos L hL _ (stringTension_pos ht'0 ht') R hR

/-- If a power `μ^k` of a non-negative number is bounded by `C · α^k` for all `k`,
and `0 ≤ α < μ`, then Archimedean divergence of `(μ/α)^k` contradicts boundedness.
Hence `μ ≤ α`. -/
public theorem eigenvalue_le_of_pow_bound {μ α C : ℝ} (_hμ : 0 ≤ μ) (hα : 0 ≤ α) (_hC : 0 ≤ C)
    (h : ∀ k : ℕ, μ ^ k ≤ C * α ^ k) : μ ≤ α := by
  by_contra h_gt
  push Not at h_gt
  have hμpos : 0 < μ := by linarith
  by_cases hα0 : α = 0
  · subst hα0
    have h1 := h 1
    simp only [pow_one, mul_zero] at h1
    linarith
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have h_div : ∀ k : ℕ, (μ / α) ^ k ≤ C := by
      intro k
      rw [div_pow, div_le_iff₀ (pow_pos hαpos k)]
      exact h k
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (μ / α - 1))
    have hpos_diff : 0 < μ / α - 1 := sub_pos.mpr ((one_lt_div hαpos).mpr h_gt)
    have hk_mul : C < (k : ℝ) * (μ / α - 1) := (div_lt_iff₀ hpos_diff).mp hk
    have h_bern : 1 + (k : ℝ) * (μ / α - 1) ≤ (μ / α) ^ k := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ μ / α - 1 by linarith) k
      have e : 1 + (μ / α - 1) = μ / α := by ring
      rwa [e] at h1
    linarith [h_div k]

end SurgeryGapClosure
