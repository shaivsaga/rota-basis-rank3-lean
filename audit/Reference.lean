/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib
meta import Lean

@[expose] public section

set_option linter.unusedVariables false

open Function

namespace ReferenceClaims

section Claim1
universe u_1
def claim1 (_ :
    ∀ {α : Type u_1} (M : Matroid α) (n : ℕ)
      (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
      (hdisj : Pairwise (Disjoint on B)),
      ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
        ∀ i j, (C i ∩ B j).ncard = 1
    ) : Unit := ()
end Claim1

end ReferenceClaims

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `ReferenceClaims.claim1
  Lean.logInfo m!"RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three : {info.type.bindingDomain!}"
