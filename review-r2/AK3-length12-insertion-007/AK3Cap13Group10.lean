import AK3Cap13Shard0270
import AK3Cap13Shard0271
import AK3Cap13Shard0272
import AK3Cap13Shard0273
import AK3Cap13Shard0274
import AK3Cap13Shard0275
import AK3Cap13Shard0276
import AK3Cap13Shard0277
import AK3Cap13Shard0278
import AK3Cap13Shard0279
import AK3Cap13Shard0280
import AK3Cap13Shard0281
import AK3Cap13Shard0282
import AK3Cap13Shard0283
import AK3Cap13Shard0284
import AK3Cap13Shard0285
import AK3Cap13Shard0286
import AK3Cap13Shard0287
import AK3Cap13Shard0288
import AK3Cap13Shard0289
import AK3Cap13Shard0290
import AK3Cap13Shard0291
import AK3Cap13Shard0292
import AK3Cap13Shard0293
import AK3Cap13Shard0294
import AK3Cap13Shard0295
import AK3Cap13Shard0296
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group10 : List (List Int) := [suffix270,suffix271,suffix272,suffix273,suffix274,suffix275,suffix276,suffix277,suffix278,suffix279,suffix280,suffix281,suffix282,suffix283,suffix284,suffix285,suffix286,suffix287,suffix288,suffix289,suffix290,suffix291,suffix292,suffix293,suffix294,suffix295,suffix296]
theorem groupClose10 (b v : List Int) (hb : b ∈ group10) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group10,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close270 v hv
  · subst b; exact close271 v hv
  · subst b; exact close272 v hv
  · subst b; exact close273 v hv
  · subst b; exact close274 v hv
  · subst b; exact close275 v hv
  · subst b; exact close276 v hv
  · subst b; exact close277 v hv
  · subst b; exact close278 v hv
  · subst b; exact close279 v hv
  · subst b; exact close280 v hv
  · subst b; exact close281 v hv
  · subst b; exact close282 v hv
  · subst b; exact close283 v hv
  · subst b; exact close284 v hv
  · subst b; exact close285 v hv
  · subst b; exact close286 v hv
  · subst b; exact close287 v hv
  · subst b; exact close288 v hv
  · subst b; exact close289 v hv
  · subst b; exact close290 v hv
  · subst b; exact close291 v hv
  · subst b; exact close292 v hv
  · subst b; exact close293 v hv
  · subst b; exact close294 v hv
  · subst b; exact close295 v hv
  · subst b; exact close296 v hv
end AK3.Cost13.Batch
