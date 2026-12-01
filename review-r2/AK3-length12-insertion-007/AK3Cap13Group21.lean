import AK3Cap13Shard0567
import AK3Cap13Shard0568
import AK3Cap13Shard0569
import AK3Cap13Shard0570
import AK3Cap13Shard0571
import AK3Cap13Shard0572
import AK3Cap13Shard0573
import AK3Cap13Shard0574
import AK3Cap13Shard0575
import AK3Cap13Shard0576
import AK3Cap13Shard0577
import AK3Cap13Shard0578
import AK3Cap13Shard0579
import AK3Cap13Shard0580
import AK3Cap13Shard0581
import AK3Cap13Shard0582
import AK3Cap13Shard0583
import AK3Cap13Shard0584
import AK3Cap13Shard0585
import AK3Cap13Shard0586
import AK3Cap13Shard0587
import AK3Cap13Shard0588
import AK3Cap13Shard0589
import AK3Cap13Shard0590
import AK3Cap13Shard0591
import AK3Cap13Shard0592
import AK3Cap13Shard0593
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group21 : List (List Int) := [suffix567,suffix568,suffix569,suffix570,suffix571,suffix572,suffix573,suffix574,suffix575,suffix576,suffix577,suffix578,suffix579,suffix580,suffix581,suffix582,suffix583,suffix584,suffix585,suffix586,suffix587,suffix588,suffix589,suffix590,suffix591,suffix592,suffix593]
theorem groupClose21 (b v : List Int) (hb : b ∈ group21) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group21,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close567 v hv
  · subst b; exact close568 v hv
  · subst b; exact close569 v hv
  · subst b; exact close570 v hv
  · subst b; exact close571 v hv
  · subst b; exact close572 v hv
  · subst b; exact close573 v hv
  · subst b; exact close574 v hv
  · subst b; exact close575 v hv
  · subst b; exact close576 v hv
  · subst b; exact close577 v hv
  · subst b; exact close578 v hv
  · subst b; exact close579 v hv
  · subst b; exact close580 v hv
  · subst b; exact close581 v hv
  · subst b; exact close582 v hv
  · subst b; exact close583 v hv
  · subst b; exact close584 v hv
  · subst b; exact close585 v hv
  · subst b; exact close586 v hv
  · subst b; exact close587 v hv
  · subst b; exact close588 v hv
  · subst b; exact close589 v hv
  · subst b; exact close590 v hv
  · subst b; exact close591 v hv
  · subst b; exact close592 v hv
  · subst b; exact close593 v hv
end AK3.Cost13.Batch
