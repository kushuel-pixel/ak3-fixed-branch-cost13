import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard10
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert10_0 : checkSlice cand10 cutMask10 0 20 = true := by decide +kernel
#print axioms cutCert10_0
end AK3.FactorLower.Shortlist
