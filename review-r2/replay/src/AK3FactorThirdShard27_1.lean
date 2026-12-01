import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard27
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert27_1 : checkSlice cand27 cutMask27 20 20 = true := by decide +kernel
#print axioms cutCert27_1
end AK3.FactorLower.Shortlist
