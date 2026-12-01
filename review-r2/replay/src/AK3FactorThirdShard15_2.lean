import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard15
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert15_2 : checkSlice cand15 cutMask15 40 20 = true := by decide +kernel
#print axioms cutCert15_2
end AK3.FactorLower.Shortlist
