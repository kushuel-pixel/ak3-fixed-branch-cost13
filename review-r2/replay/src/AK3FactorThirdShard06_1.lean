import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard06
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert06_1 : checkSlice cand06 cutMask06 20 20 = true := by decide +kernel
#print axioms cutCert06_1
end AK3.FactorLower.Shortlist
