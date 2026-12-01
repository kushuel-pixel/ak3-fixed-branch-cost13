import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard12
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert12_2 : checkSlice cand12 cutMask12 40 20 = true := by decide +kernel
#print axioms cutCert12_2
end AK3.FactorLower.Shortlist
