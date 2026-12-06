/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PolygonalComplex.AreaBound
public import TauCeti.Combinatorics.PolygonalComplex.AreaLawBound

/-!

# The box in axial gauge: the incidence without the `y` links, and a rectangle with a time offset

In axial gauge the links in the time direction (`y`) are set to `+1`: the incidence `ainc` of the
plaquettes of the box `A × B × C` on the remaining links (`x` and `z`) is the restriction of
`AreaBound.cinc` to those links. The loop `rectAx R k j₀ k₀` is the set of `xy` plaquettes of the
rectangle of `R` columns and `k` time steps starting at time `j₀`, at height `k₀`.

## Main results

- `AreaBound.ALink`, `AreaBound.aemb`, `AreaBound.ainc`, `AreaBound.rectAx` : the definitions.
- `AreaBound.adj_ainc` : adjacency for `ainc` implies adjacency for `cinc` (so the degree bound
  `Δ` for the box also bounds the degree for `ainc`).

-/

open Finset

namespace AreaBound

variable (A B C : ℕ)

/-- Links of the box in axial gauge: `x` and `z` links (the `y` links are gauge fixed to `+1`). -/
public abbrev ALink :=
  (Fin A × Fin (B + 1) × Fin (C + 1)) ⊕ (Fin (A + 1) × Fin (B + 1) × Fin C)

/-- The embedding of the axial links in the links of the box. -/
@[expose]
public def aemb : ALink A B C → CLink A B C
  | .inl x => .inl x
  | .inr z => .inr (.inr z)

/-- The incidence of the plaquettes on the axial links. -/
@[expose]
public def ainc : CPlaq A B C → ALink A B C → ZMod 2 := fun p l => cinc A B C p (aemb A B C l)

open Classical in
/-- The `xy` plaquettes of the rectangle of `R` columns and `k` time steps starting at time `j₀`,
at height `k₀`. -/
@[expose]
public noncomputable def rectAx (R k j₀ : ℕ) (k₀ : Fin (C + 1)) : Finset (CPlaq A B C) :=
  Finset.univ.filter fun p => match p with
    | .inl (i, j, k') => i.val < R ∧ j₀ ≤ j.val ∧ j.val < j₀ + k ∧ k' = k₀
    | _ => False

/-- Adjacency for `ainc` implies adjacency for `cinc`. -/
public lemma adj_ainc {p q : CPlaq A B C} (h : Z2Gauge.Adj (ainc A B C) p q) :
    Z2Gauge.Adj (cinc A B C) p q := by
  obtain ⟨hne, l, h1, h2⟩ := h
  exact ⟨hne, aemb A B C l, h1, h2⟩

end AreaBound
