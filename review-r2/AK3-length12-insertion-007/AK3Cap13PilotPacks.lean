import AK3Cap13Shard0000
import AK3Cap13Shard0001
import AK3Cap13Shard0002
import AK3Cap13Shard0684
import AK3Cap13Pack000
import AK3Cap13Pack001

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorLower.Shortlist
open AK3.FactorLower AK3.LabelReplay.Grounding

def pilotPackSuffixes : List (List Int) := [suffix0,suffix1,suffix2,suffix3,suffix4,suffix5,suffix6,suffix7,suffix8,suffix9,suffix10,suffix684]

theorem close_pilot_packs (b v : List Int) (hb : b ∈ pilotPackSuffixes) (hv : v ∈ dfaShardWords b 6) :
    ClosedSkeleton12 v := by
  simp only [pilotPackSuffixes,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close0 v hv
  · subst b; exact close1 v hv
  · subst b; exact close2 v hv
  · subst b; exact close3 v hv
  · subst b; exact close4 v hv
  · subst b; exact close5 v hv
  · subst b; exact close6 v hv
  · subst b; exact close7 v hv
  · subst b; exact close8 v hv
  · subst b; exact close9 v hv
  · subst b; exact close10 v hv
  · subst b; exact close684 v hv

theorem no_solution_pilot_pack_suffixes (j : Int) (d : B) (w : List Signed)
    (hlen : (reducedInput w).length = 12)
    (hb : (reducedInput w).drop 6 ∈ pilotPackSuffixes) :
    compareZ j d ≠ target (liftedInput w) := by
  intro sol
  let a := reducedInput w
  let r := inputResidue w
  have hp : RawPasses a r := original_raw_passes j d w sol
  obtain ⟨_,hh⟩ := (two_tests_characterization a (reducedInput_reduced w) r.val).mp
    ⟨(first_eq_full a r).trans hp.1,(second_eq_full a r).trans hp.2.1⟩
  let pre := a.take 6
  let b := a.drop 6
  have eq : pre ++ b = a := List.take_append_drop _ _
  have lp : pre.length = 6 := by simp [pre,a,hlen]
  have hc := collectExact12_cover pre b (eq ▸ reducedInput_reduced w) (eq ▸ hh)
  rw [eq,lp] at hc
  exact closedSkeleton12_no_solution j d w (close_pilot_packs b a hb hc) sol

#print axioms no_solution_pilot_pack_suffixes
end AK3.Cost13.Batch
