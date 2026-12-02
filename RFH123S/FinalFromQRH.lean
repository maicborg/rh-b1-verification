import RFH123S.QRHPortAudit
import RFH123S.ConditionalErrorFromQRH

open Lean Elab Command

namespace RFH123S

run_cmd do
  let env ← getEnv
  for m in [`New.Main, `RFH123S.Baseline] do
    if env.header.moduleNames.contains m then
      throwError "Unexpected terminal import: {m}"
  if env.contains `RFH123S.original_rh_control then
    throwError "Baseline theorem leaked into the proof environment"
  logInfo "Terminal import exclusion: PASS"

theorem rh_rfh123s : RiemannZetaZerosOnLine :=
  rh_of_qrh_halfplane entireL_ne_zero_qrh_v33

#check rh_rfh123s
#print axioms rh_rfh123s
end RFH123S
