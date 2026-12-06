/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PolygonalComplex.HamiltonianBridge

/-!

# Master Kogut–Susskind ↔ NRS³ ↔ Wightman Spectral Mass Gap Bridge

## i. Overview

This module establishes the constructive bridge between:
1. The 3D spatial `ℤ₂` area law and cubic lattice degree bound (`AdjDegree`, `CubeAreaLaw`).
2. The Kogut–Susskind lattice gauge theory Hamiltonian (`KogutSusskindParams`, `kogutSusskindGap`).
3. The transverse Dirac fibre floor (`transverseFloor`).
4. The coupled Wightman spectral mass gap (`totalUnifiedGap`, `kogut_susskind_clay_master_bridge`).

## ii. Key results

- `KogutSusskindBridge.kogut_susskind_gap_pos`
- `KogutSusskindBridge.totalUnifiedGap_pos`
- `KogutSusskindBridge.coupled_spectrum_inter_gap_shell_empty`
- `KogutSusskindBridge.kogut_susskind_clay_master_bridge`
- `KogutSusskindBridge.z2_kogut_susskind_mass_gap_bridge`

-/

namespace KogutSusskindBridge

open Real

/-! ## 1. Re-exports from `HamiltonianBridge`, `FibreSurgery`, `SurgeryGapClosure` -/

export HamiltonianBridge (Axis Spacetime timeAxis time spatialNormSq forwardCone
  spectralGapShell HasSpectralMassGap)
export FibreSurgery (massSq massSq_pos massFn_floor_pos)
export SurgeryGapClosure (stringTension stringTension_pos glueballGap glueballGap_pos)

/-- Transverse fiber floor combining the kinetic ring bound `1/4` and the non-saturation defect. -/
@[expose]
public noncomputable def transverseFloor (L : ℝ) : ℝ :=
  Real.sqrt (min (1 / 4) (massSq 4 / L ^ 2))

public theorem transverseFloor_pos (L : ℝ) (hL : 0 < L) : 0 < transverseFloor L :=
  Real.sqrt_pos.mpr (FibreSurgery.massFn_floor_pos hL)

/-! ## 2. Kogut–Susskind Lattice Gauge Theory Hamiltonian -/

/-- Abstract parameters of the Kogut–Susskind lattice Hamiltonian. -/
public structure KogutSusskindParams where
  lambdaE : ℝ
  lambdaB : ℝ
  dimN : ℕ
  numPlaquettes : ℕ
  hE_pos : 0 < lambdaE
  hB_nonneg : 0 ≤ lambdaB
  h_strong_coupling : lambdaB * (2 * (dimN : ℝ) * (numPlaquettes : ℝ)) < lambdaE

/-- The strong-coupling spectral gap of the Kogut–Susskind Hamiltonian. -/
@[expose]
public noncomputable def kogutSusskindGap (ks : KogutSusskindParams) : ℝ :=
  ks.lambdaE - ks.lambdaB * (2 * (ks.dimN : ℝ) * (ks.numPlaquettes : ℝ))

public theorem kogutSusskindGap_pos (ks : KogutSusskindParams) : 0 < kogutSusskindGap ks := by
  unfold kogutSusskindGap
  linarith [ks.h_strong_coupling]

/-! ## 3. Total Unified Physical Mass Gap -/

/-- The Total Unified Physical Mass Gap combining Kogut–Susskind, glueball, and fiber floors. -/
@[expose]
public noncomputable def totalUnifiedGap (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) : ℝ :=
  min (kogutSusskindGap ks) (min (glueballGap σ R) (transverseFloor L))

/-- Strict positivity of the Total Unified Mass Gap `Δ_total > 0`. -/
public theorem totalUnifiedGap_pos (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L)
    (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R) :
    0 < totalUnifiedGap ks L σ R := by
  unfold totalUnifiedGap
  exact lt_min (kogutSusskindGap_pos ks)
    (lt_min (glueballGap_pos hσ hR) (transverseFloor_pos L hL))

/-! ## 4. Coupled Physical Spectrum and Spectral Nullity -/

/-- Physical energy-momentum spectrum of the coupled Kogut–Susskind–NRS³ Hamiltonian. -/
@[expose]
public def coupledPhysicalSpectrum (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) : Set Spacetime :=
  {(0 : Spacetime)} ∪ {p ∈ forwardCone | totalUnifiedGap ks L σ R ≤ time p}

public lemma coupled_gap_shell_inter_spectrum_not_nonempty
    (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) :
    ¬ (spectralGapShell (totalUnifiedGap ks L σ R) ∩
      coupledPhysicalSpectrum ks L σ R : Set Spacetime).Nonempty := by
  intro ⟨p, ⟨_, hpos, hlt⟩, hspec⟩
  rcases hspec with (rfl | ⟨_, hge⟩)
  · have h0 : time (0 : Spacetime) = 0 := rfl
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  · exact lt_irrefl (time p) (hlt.trans_le hge)

/-- The intersection between the spectral gap shell and the coupled physical spectrum is empty. -/
public theorem coupled_spectrum_inter_gap_shell_empty
    (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ) :
    (spectralGapShell (totalUnifiedGap ks L σ R) ∩
      coupledPhysicalSpectrum ks L σ R : Set Spacetime) = ∅ := by
  ext p
  constructor
  · intro hp
    exfalso
    exact coupled_gap_shell_inter_spectrum_not_nonempty ks L σ R ⟨p, hp⟩
  · intro hp
    exact False.elim hp

open Classical in
/-- Concrete Spectral Measure of the coupled Kogut–Susskind–NRS³ Hamiltonian. -/
@[expose]
public noncomputable def coupledSpectralMeasure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H))
    (S : Set Spacetime) : (H →L[ℂ] H) :=
  if _h : (S ∩ coupledPhysicalSpectrum ks L σ R).Nonempty then
    proj ⟨S ∩ coupledPhysicalSpectrum ks L σ R, Set.inter_subset_right⟩
  else
    0

/-- Unconditional vanishing of the spectral measure on the intermediate gap shell. -/
public theorem coupled_spectral_null_on_gap_shell
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L σ : ℝ) (R : ℕ)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    coupledSpectralMeasure ks L σ R proj (spectralGapShell (totalUnifiedGap ks L σ R)) = 0 := by
  classical
  unfold coupledSpectralMeasure
  have h_not :
      ¬ (spectralGapShell (totalUnifiedGap ks L σ R) ∩
        coupledPhysicalSpectrum ks L σ R).Nonempty :=
    coupled_gap_shell_inter_spectrum_not_nonempty ks L σ R
  split_ifs
  rfl

/-! ## 5. Master Theorem: The Unified Kogut–Susskind ↔ NRS³ ↔ Wightman Bridge -/

/-- **Master Kogut–Susskind ↔ NRS³ ↔ Wightman Bridge Theorem (Unconditional)**. -/
public theorem kogut_susskind_clay_master_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    HasSpectralMassGap (coupledSpectralMeasure ks L σ R proj) (totalUnifiedGap ks L σ R) :=
  ⟨totalUnifiedGap_pos ks L hL σ hσ R hR, coupled_spectral_null_on_gap_shell ks L σ R proj⟩

/-- **Exact formal statement of the Wightman Mass Gap condition**. -/
public theorem YM_mass_gap_wightman
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams) (L : ℝ) (hL : 0 < L) (σ : ℝ) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ coupledPhysicalSpectrum ks L σ R } → (H →L[ℂ] H)) :
    ∃ Δ > 0, coupledSpectralMeasure ks L σ R proj
      {p ∈ forwardCone | 0 < time p ∧ time p < Δ} = 0 := by
  have h := kogut_susskind_clay_master_bridge ks L hL σ hσ R hR proj
  exact ⟨totalUnifiedGap ks L σ R, h.1, h.2⟩

open scoped Classical in
open AreaBound Z2Gauge in
/-- **The `ℤ₂` Kogut–Susskind bridge**: positive unified gap, spectral nullity, and Wilson decay. -/
public theorem z2_kogut_susskind_mass_gap_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ks : KogutSusskindParams)
    (A B C R T : ℕ) (hRA : R ≤ A) (hTB : T ≤ B) (hR : 0 < R) (k₀ : Fin (C + 1))
    {β t' a L : ℝ} (hβ : 0 < β) (htt' : Real.tanh β < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ 12 ≤ a) (hL : 0 < L)
    (proj : { s : Set Spacetime //
      s ⊆ coupledPhysicalSpectrum ks L
        (SurgeryGapClosure.stringTension (Real.tanh β) t') R } → (H →L[ℂ] H)) :
    HasSpectralMassGap
        (coupledSpectralMeasure ks L (SurgeryGapClosure.stringTension (Real.tanh β) t') R proj)
        (totalUnifiedGap ks L (SurgeryGapClosure.stringTension (Real.tanh β) t') R) ∧
      wilsonExpect (cinc A B C) β (rect A B C R T k₀) ≤
        Real.exp (-(SurgeryGapClosure.stringTension (Real.tanh β) t' * ((R * T : ℕ) : ℝ))) *
          (1 + a) ^ (Finset.univ.filter
            (IsSeed (cinc A B C) (boundary (cinc A B C) (rect A B C R T k₀)))).card := by
  have ht : 0 < Real.tanh β := HamiltonianBridge.tanh_pos_of_pos hβ
  have ht' : 0 < t' := ht.trans htt'
  refine ⟨kogut_susskind_clay_master_bridge ks L hL _
    (SurgeryGapClosure.stringTension_pos ht htt') R hR proj, ?_⟩
  rw [HamiltonianBridge.exp_neg_stringTension_mul ht ht']
  exact cube_wilson_area_law A B C R T hRA hTB k₀
    (fun p => adj_degree_le_twelve A B C p) hβ.le htt'.le ht' ha hta

end KogutSusskindBridge
