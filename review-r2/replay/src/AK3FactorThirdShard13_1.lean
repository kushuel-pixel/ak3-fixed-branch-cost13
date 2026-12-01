import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard13
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert13_1 : checkSlice cand13 cutMask13 20 20 = true := by decide +kernel
#print axioms cutCert13_1
end AK3.FactorLower.Shortlist
