import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard32
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert32_0 : checkSlice cand32 cutMask32 0 20 = true := by decide +kernel
#print axioms cutCert32_0
end AK3.FactorLower.Shortlist
