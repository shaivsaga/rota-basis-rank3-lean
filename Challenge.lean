/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

namespace RotaBasisConjecture

open Function

/-- Rota's basis conjecture holds for matroids of rank at most $3$ (W. Chan, 1995). -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  sorry

end RotaBasisConjecture
