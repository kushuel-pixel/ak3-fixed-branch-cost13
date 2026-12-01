import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard04
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert04_0 : checkSlice cand04 cutMask04 0 20 = true := by decide +kernel
#print axioms cutCert04_0
end AK3.FactorLower.Shortlist
