import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard04
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert04_2 : checkSlice cand04 cutMask04 40 20 = true := by decide +kernel
#print axioms cutCert04_2
end AK3.FactorLower.Shortlist
