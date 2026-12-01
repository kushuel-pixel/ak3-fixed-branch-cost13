import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard19
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert19_2 : checkSlice cand19 cutMask19 40 20 = true := by decide +kernel
#print axioms cutCert19_2
end AK3.FactorLower.Shortlist
