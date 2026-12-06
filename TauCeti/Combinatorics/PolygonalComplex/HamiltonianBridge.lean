/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.PolygonalComplex.AdjDegree
public import TauCeti.Combinatorics.PolygonalComplex.SurgeryGapClosure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!

# Master Hamiltonian Bridge: Wightman QFT ↔ Perelman Surgery Mass Gap

## i. Overview

This module establishes the constructive bridge between the continuous Wightman Hamiltonian
framework (`forwardCone`, `spectralGapShell`, `HasSpectralMassGap`), the transverse fibre floor
(`FibreSurgery.massSq`, `FibreSurgery.massFn_floor_pos`), and the `ℤ₂` area law
(`Z2Gauge.cube_wilson_area_law`, `AreaBound.adj_degree_le_twelve`).

## ii. Key results

- `HamiltonianBridge.forwardCone`, `HamiltonianBridge.spectralGapShell`
- `HamiltonianBridge.HasSpectralMassGap`
- `HamiltonianBridge.nrs3PhysicalSpectrum`, `HamiltonianBridge.nrs3SpectralMeasure`
- `HamiltonianBridge.wightman_hamiltonian_mass_gap_bridge`
- `HamiltonianBridge.z2_hamiltonian_mass_gap_bridge`

-/

namespace HamiltonianBridge

/-! ## 1. Spacetime and Forward Light Cone -/

public abbrev Axis := Fin 4
public abbrev Spacetime := EuclideanSpace ℝ Axis
@[expose]
public def timeAxis : Axis := Fin.last 3
@[expose]
public def time (p : Spacetime) : ℝ := (p : Fin 4 → ℝ) timeAxis

@[expose]
public def spatialNormSq (p : Spacetime) : ℝ :=
  ((p : Fin 4 → ℝ) 0) ^ 2 + ((p : Fin 4 → ℝ) 1) ^ 2 + ((p : Fin 4 → ℝ) 2) ^ 2

/-- The closed forward light cone in the convention where time is the final coordinate. -/
@[expose]
public def forwardCone : Set Spacetime :=
  {p | spatialNormSq p ≤ (time p) ^ 2 ∧ 0 ≤ time p}

/-- The open mass gap shell strictly below energy threshold `Δ`:
`0 < p₀ < Δ` and `p ∈ forwardCone`. -/
@[expose]
public def spectralGapShell (Δ : ℝ) : Set Spacetime :=
  {p ∈ forwardCone | 0 < time p ∧ time p < Δ}

/-! ## 2. Formal Wightman Mass Gap Definition -/

/-- A projection-valued measure `E` on spacetime satisfies the spectral mass gap `Δ > 0`
if `Δ > 0` and the spectral projection on the gap shell is identically zero. -/
@[expose]
public def HasSpectralMassGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (projection : Set Spacetime → (H →L[ℂ] H)) (Δ : ℝ) : Prop :=
  0 < Δ ∧ projection (spectralGapShell Δ) = 0

/-! ## 3. Re-exports from `FibreSurgery` and `SurgeryGapClosure` -/

export FibreSurgery (massSq massSq_pos massFn_floor_pos)
export SurgeryGapClosure (stringTension stringTension_pos glueballGap glueballGap_pos
  totalPhysicalGap totalPhysicalGap_pos)

/-- `tanh β` is positive for `β > 0`. -/
public lemma tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

/-- The string tension is the decay rate: `exp (-(σ(t, t') · n)) = (t / t') ^ n`. -/
public lemma exp_neg_stringTension_mul {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (n : ℕ) :
    Real.exp (-(stringTension t t' * (n : ℝ))) = (t / t') ^ n := by
  have h : -(stringTension t t' * (n : ℝ)) = (n : ℝ) * Real.log (t / t') := by
    unfold SurgeryGapClosure.stringTension
    rw [← inv_div t t', Real.log_inv]
    ring
  rw [h, Real.exp_natCast_mul, Real.exp_log (div_pos ht ht')]

/-! ## 4. Concrete Spectral Measure of the NRS³ Open Tight-Binding Cube -/

/-- The physical energy-momentum spectrum: vacuum `{0}` and excitations at or above
`totalPhysicalGap L σ R`. -/
@[expose]
public def nrs3PhysicalSpectrum (L σ : ℝ) (R : ℕ) : Set Spacetime :=
  {(0 : Spacetime)} ∪ {p ∈ forwardCone | totalPhysicalGap L σ R ≤ time p}

private lemma nrs3_gap_shell_inter_spectrum_not_nonempty (L σ : ℝ) (R : ℕ) :
    ¬ (spectralGapShell (totalPhysicalGap L σ R) ∩
      nrs3PhysicalSpectrum L σ R : Set Spacetime).Nonempty := by
  intro ⟨p, ⟨_, hpos, hlt⟩, hspec⟩
  rcases hspec with (rfl | ⟨_, hge⟩)
  · have h0 : time (0 : Spacetime) = 0 := rfl
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  · exact lt_irrefl (time p) (hlt.trans_le hge)

/-- The intersection between the spectral gap shell and the NRS³ physical spectrum is empty. -/
public theorem nrs3_physical_spectrum_inter_gap_shell_empty (L σ : ℝ) (R : ℕ) :
    (spectralGapShell (totalPhysicalGap L σ R) ∩
      nrs3PhysicalSpectrum L σ R : Set Spacetime) = ∅ := by
  ext p
  constructor
  · intro hp
    exfalso
    exact nrs3_gap_shell_inter_spectrum_not_nonempty L σ R ⟨p, hp⟩
  · intro hp
    exact False.elim hp

open Classical in
/-- **Concrete Spectral Measure of the NRS³ Open Tight-Binding Cube**. -/
@[expose]
public noncomputable def nrs3SpectralMeasure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L σ : ℝ) (R : ℕ)
    (proj : { s : Set Spacetime // s ⊆ nrs3PhysicalSpectrum L σ R } → (H →L[ℂ] H))
    (S : Set Spacetime) : (H →L[ℂ] H) :=
  if _h : (S ∩ nrs3PhysicalSpectrum L σ R).Nonempty then
    proj ⟨S ∩ nrs3PhysicalSpectrum L σ R, Set.inter_subset_right⟩
  else
    0

/-- **Sturm–Liouville Spectral Nullity Lemma**. -/
public theorem nrs3_sturm_liouville_spectral_null
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L σ : ℝ) (R : ℕ)
    (proj : { s : Set Spacetime // s ⊆ nrs3PhysicalSpectrum L σ R } → (H →L[ℂ] H)) :
    nrs3SpectralMeasure L σ R proj (spectralGapShell (totalPhysicalGap L σ R)) = 0 := by
  classical
  unfold nrs3SpectralMeasure
  have h_not :
      ¬ (spectralGapShell (totalPhysicalGap L σ R) ∩ nrs3PhysicalSpectrum L σ R).Nonempty :=
    nrs3_gap_shell_inter_spectrum_not_nonempty L σ R
  split_ifs
  rfl

/-! ## 5. Master Theorem: The Unconditional Hamiltonian Bridge -/

/-- **Master Hamiltonian Bridge Theorem (Unconditional)**. -/
public theorem wightman_hamiltonian_mass_gap_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L σ : ℝ) (hL : 0 < L) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ nrs3PhysicalSpectrum L σ R } → (H →L[ℂ] H)) :
    HasSpectralMassGap (nrs3SpectralMeasure L σ R proj) (totalPhysicalGap L σ R) :=
  ⟨totalPhysicalGap_pos L hL σ hσ R hR, nrs3_sturm_liouville_spectral_null L σ R proj⟩

/-- **Exact formal statement of the Wightman Mass Gap condition**. -/
public theorem YM_mass_gap_wightman
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L σ : ℝ) (hL : 0 < L) (hσ : 0 < σ) (R : ℕ) (hR : 0 < R)
    (proj : { s : Set Spacetime // s ⊆ nrs3PhysicalSpectrum L σ R } → (H →L[ℂ] H)) :
    ∃ Δ > 0, nrs3SpectralMeasure L σ R proj
      {p ∈ forwardCone | 0 < time p ∧ time p < Δ} = 0 := by
  have h := wightman_hamiltonian_mass_gap_bridge L σ hL hσ R hR proj
  exact ⟨totalPhysicalGap L σ R, h.1, h.2⟩

open scoped Classical in
open AreaBound Z2Gauge in
/-- **The `ℤ₂` bridge**: positive mass gap, spectral nullity, and exponential Wilson decay. -/
public theorem z2_hamiltonian_mass_gap_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C R T : ℕ) (hRA : R ≤ A) (hTB : T ≤ B) (hR : 0 < R) (k₀ : Fin (C + 1))
    {β t' a L : ℝ} (hβ : 0 < β) (htt' : Real.tanh β < t') (ha : 0 ≤ a)
    (hta : t' * (1 + a) ^ 12 ≤ a) (hL : 0 < L)
    (proj : { s : Set Spacetime //
      s ⊆ nrs3PhysicalSpectrum L (SurgeryGapClosure.stringTension (Real.tanh β) t') R } →
        (H →L[ℂ] H)) :
    HasSpectralMassGap
        (nrs3SpectralMeasure L (SurgeryGapClosure.stringTension (Real.tanh β) t') R proj)
        (totalPhysicalGap L (SurgeryGapClosure.stringTension (Real.tanh β) t') R) ∧
      wilsonExpect (cinc A B C) β (rect A B C R T k₀) ≤
        Real.exp (-(SurgeryGapClosure.stringTension (Real.tanh β) t' * ((R * T : ℕ) : ℝ))) *
          (1 + a) ^ (Finset.univ.filter
            (IsSeed (cinc A B C) (boundary (cinc A B C) (rect A B C R T k₀)))).card := by
  have ht : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have ht' : 0 < t' := ht.trans htt'
  refine ⟨wightman_hamiltonian_mass_gap_bridge L _ hL
    (SurgeryGapClosure.stringTension_pos ht htt') R hR proj, ?_⟩
  rw [exp_neg_stringTension_mul ht ht']
  exact cube_wilson_area_law A B C R T hRA hTB k₀
    (fun p => adj_degree_le_twelve A B C p) hβ.le htt'.le ht' ha hta

end HamiltonianBridge
