module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three
  Lean.logInfo m!"RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three : {info.type}"
