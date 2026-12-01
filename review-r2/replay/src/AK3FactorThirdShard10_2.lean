import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard10
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert10_2 : checkSlice cand10 cutMask10 40 20 = true := by decide +kernel
#print axioms cutCert10_2
end AK3.FactorLower.Shortlist
