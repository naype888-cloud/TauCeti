/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PolygonalComplex.KogutSusskindBridge

/-!

# Unified Mass Gap and Gravitational Coupling

## i. Overview

This module collects the unified mass gap (`KogutSusskindBridge.totalUnifiedGap`), the closed-form
defect mass in `d = 4` (`massSq4 = (99 - 42 √5) / 5 - 1 > 0`) bounded above by the Szegő constant
`π² / 3 - 3`, the quantum-time energy cost identity, and the weak-field gravitational coupling
`gravitationalCoupling_canonical`.

-/

namespace TotalUnifiedGap

open TauCeti.Coherence

export KogutSusskindBridge (Axis Spacetime timeAxis time spatialNormSq forwardCone
  spectralGapShell HasSpectralMassGap transverseFloor transverseFloor_pos
  KogutSusskindParams kogutSusskindGap kogutSusskindGap_pos
  totalUnifiedGap totalUnifiedGap_pos
  coupledPhysicalSpectrum coupled_gap_shell_inter_spectrum_not_nonempty
  coupled_spectrum_inter_gap_shell_empty coupledSpectralMeasure coupled_spectral_null_on_gap_shell
  z2_kogut_susskind_mass_gap_bridge)
export FibreSurgery (massSq massSq_pos)
export SurgeryGapClosure (stringTension stringTension_pos glueballGap glueballGap_pos)

/-- Universal Szegő upper bound: `π² / 3 - 3`. -/
@[expose]
public noncomputable def szegoBound : ℝ := Real.pi ^ 2 / 3 - 3

public theorem szegoBound_eq_massSqInf : szegoBound = FibreSurgery.massSqInf := rfl

/-- Closed-form mass defect in `d = 4`: `(99 - 42 √5) / 5 - 1`. -/
@[expose]
public noncomputable def massSq4 : ℝ := (99 - 42 * Real.sqrt 5) / 5 - 1

public theorem massSq4_pos : 0 < massSq4 := by
  unfold massSq4
  have h5 : Real.sqrt 5 < 2.237 := by
    rw [Real.sqrt_lt'] <;> norm_num
  linarith

public theorem massSq4_lt_szego : massSq4 < szegoBound := by
  unfold massSq4 szegoBound
  have h5 : 2.236 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt'] <;> norm_num
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  nlinarith

public theorem massSq4_eq_massSq : massSq4 = FibreSurgery.massSq 4 := by
  unfold massSq4 FibreSurgery.massSq
  rw [CoherenceConstantSq_four_eq]

public theorem transverseFloor_eq (L : ℝ) :
    transverseFloor L = Real.sqrt (min (1 / 4) (massSq4 / L ^ 2)) := by
  rw [massSq4_eq_massSq]
  rfl

public theorem total_unified_gap_master_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    HasSpectralMassGap (coupledSpectralMeasure ks L σ R proj) (totalUnifiedGap ks L σ R) :=
  KogutSusskindBridge.kogut_susskind_clay_master_bridge ks L hL σ hσ R hR proj

public theorem YM_mass_gap_wightman
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    ∃ Δ > 0, coupledSpectralMeasure ks L σ R proj
      {p ∈ forwardCone | 0 < time p ∧ time p < Δ} = 0 :=
  KogutSusskindBridge.YM_mass_gap_wightman ks L hL σ hσ R hR proj

/-- Quantum-time energy cost `ΔE = hbar / (2 τ)`. -/
@[expose]
public noncomputable def MandelstamTammEnergyCost (hbar : ℝ) (τ : ℝ) : ℝ := hbar / (2 * τ)

@[expose]
public def MassGapIsQuantumTimeEnergyCost (Δ hbar τ_quantum : ℝ) : Prop :=
  Δ = MandelstamTammEnergyCost hbar τ_quantum ∧ 0 < Δ

@[expose]
public noncomputable def quantumCharacteristicTime (hbar : ℝ) (Δ : ℝ) : ℝ := hbar / (2 * Δ)

public theorem mass_gap_identically_quantum_time_cost (hbar Δ : ℝ)
    (_hhb : 0 < hbar) (hΔ : 0 < Δ) :
    MassGapIsQuantumTimeEnergyCost Δ hbar (quantumCharacteristicTime hbar Δ) := by
  constructor
  · unfold MandelstamTammEnergyCost quantumCharacteristicTime
    have _h2Δ : 2 * Δ ≠ 0 := by linarith
    field_simp
  · exact hΔ

@[expose]
public noncomputable def planckMassSq (hbar c G : ℝ) : ℝ := hbar * c / G

@[expose]
public noncomputable def planckMass (hbar c G : ℝ) : ℝ := Real.sqrt (planckMassSq hbar c G)

@[expose]
public noncomputable def gravitationalCoupling (hbar c G m : ℝ) : ℝ :=
  G * m ^ 2 / (hbar * c)

public lemma gravitationalCoupling_eq (hbar c G m : ℝ)
    (hhb : hbar ≠ 0) (hc : c ≠ 0) (hG : G ≠ 0) :
    gravitationalCoupling hbar c G m = m ^ 2 / planckMassSq hbar c G := by
  unfold gravitationalCoupling planckMassSq
  field_simp

public structure DefectMassModel where
  CM2 : ℝ
  scale : ℝ
  CM2_nonneg : 0 ≤ CM2
  scale_pos : 0 < scale

@[expose]
public noncomputable def DefectMassModel.mass (M : DefectMassModel) : ℝ :=
  M.scale * Real.sqrt M.CM2

@[expose]
public noncomputable def canonicalDefectModel (scale : ℝ) (hscale : 0 < scale) :
    DefectMassModel where
  CM2 := massSq4
  scale := scale
  CM2_nonneg := le_of_lt massSq4_pos
  scale_pos := hscale

public theorem canonical_defect_mass_eq (scale : ℝ) (hscale : 0 < scale) :
    (canonicalDefectModel scale hscale).mass = scale * Real.sqrt massSq4 := rfl

public theorem gravitationalCoupling_canonical (scale : ℝ) (hscale : 0 < scale)
    (hbar c G : ℝ) (hhb : hbar ≠ 0) (hc : c ≠ 0) (hG : G ≠ 0) :
    gravitationalCoupling hbar c G (canonicalDefectModel scale hscale).mass =
      scale ^ 2 * massSq4 / planckMassSq hbar c G := by
  rw [gravitationalCoupling_eq hbar c G _ hhb hc hG]
  unfold canonicalDefectModel DefectMassModel.mass
  simp only
  rw [mul_pow, Real.sq_sqrt (le_of_lt massSq4_pos)]

public lemma newton_force_of_defect_masses (M₁ M₂ : DefectMassModel) (G r : ℝ) :
    G * M₁.mass * M₂.mass / r ^ 2 =
      G * (M₁.scale * M₂.scale) * (Real.sqrt M₁.CM2 * Real.sqrt M₂.CM2) / r ^ 2 := by
  unfold DefectMassModel.mass
  ring

end TotalUnifiedGap
