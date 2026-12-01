import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard22
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert22_1 : checkSlice cand22 cutMask22 20 20 = true := by decide +kernel
#print axioms cutCert22_1
end AK3.FactorLower.Shortlist
