import AK3Cap13Shard0243
import AK3Cap13Shard0244
import AK3Cap13Shard0245
import AK3Cap13Shard0246
import AK3Cap13Shard0247
import AK3Cap13Shard0248
import AK3Cap13Shard0249
import AK3Cap13Shard0250
import AK3Cap13Shard0251
import AK3Cap13Shard0252
import AK3Cap13Shard0253
import AK3Cap13Shard0254
import AK3Cap13Shard0255
import AK3Cap13Shard0256
import AK3Cap13Shard0257
import AK3Cap13Shard0258
import AK3Cap13Shard0259
import AK3Cap13Shard0260
import AK3Cap13Shard0261
import AK3Cap13Shard0262
import AK3Cap13Shard0263
import AK3Cap13Shard0264
import AK3Cap13Shard0265
import AK3Cap13Shard0266
import AK3Cap13Shard0267
import AK3Cap13Shard0268
import AK3Cap13Shard0269
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group9 : List (List Int) := [suffix243,suffix244,suffix245,suffix246,suffix247,suffix248,suffix249,suffix250,suffix251,suffix252,suffix253,suffix254,suffix255,suffix256,suffix257,suffix258,suffix259,suffix260,suffix261,suffix262,suffix263,suffix264,suffix265,suffix266,suffix267,suffix268,suffix269]
theorem groupClose9 (b v : List Int) (hb : b ∈ group9) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group9,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close243 v hv
  · subst b; exact close244 v hv
  · subst b; exact close245 v hv
  · subst b; exact close246 v hv
  · subst b; exact close247 v hv
  · subst b; exact close248 v hv
  · subst b; exact close249 v hv
  · subst b; exact close250 v hv
  · subst b; exact close251 v hv
  · subst b; exact close252 v hv
  · subst b; exact close253 v hv
  · subst b; exact close254 v hv
  · subst b; exact close255 v hv
  · subst b; exact close256 v hv
  · subst b; exact close257 v hv
  · subst b; exact close258 v hv
  · subst b; exact close259 v hv
  · subst b; exact close260 v hv
  · subst b; exact close261 v hv
  · subst b; exact close262 v hv
  · subst b; exact close263 v hv
  · subst b; exact close264 v hv
  · subst b; exact close265 v hv
  · subst b; exact close266 v hv
  · subst b; exact close267 v hv
  · subst b; exact close268 v hv
  · subst b; exact close269 v hv
end AK3.Cost13.Batch
