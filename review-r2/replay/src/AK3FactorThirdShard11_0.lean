import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard11
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert11_0 : checkSlice cand11 cutMask11 0 20 = true := by decide +kernel
#print axioms cutCert11_0
end AK3.FactorLower.Shortlist
