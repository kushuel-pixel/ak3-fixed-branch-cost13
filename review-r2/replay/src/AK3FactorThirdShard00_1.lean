import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard00
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert00_1 : checkSlice cand00 cutMask00 20 20 = true := by decide +kernel
#print axioms cutCert00_1
end AK3.FactorLower.Shortlist
