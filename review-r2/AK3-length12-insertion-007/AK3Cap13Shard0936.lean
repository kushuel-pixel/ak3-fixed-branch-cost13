import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix936 : List Int := [-1,-1,6,1,6,6]
private def w936_0 : List Int := [-1,-6,-1,-6,-1,-1,-1,-1,6,1,6,6]
private theorem k936_0 : ClosedSkeleton12 w936_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_1 : List Int := [-6,1,6,6,-1,-1,-1,-1,6,1,6,6]
private theorem k936_1 : ClosedSkeleton12 w936_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_2 : List Int := [-1,-6,-6,-1,-6,-1,-1,-1,6,1,6,6]
private theorem k936_2 : ClosedSkeleton12 w936_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_3 : List Int := [1,-6,-6,-1,6,-1,-1,-1,6,1,6,6]
private theorem k936_3 : ClosedSkeleton12 w936_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_4 : List Int := [-6,-6,-1,-6,-1,-6,-1,-1,6,1,6,6]
private theorem k936_4 : ClosedSkeleton12 w936_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_5 : List Int := [-6,-6,-1,6,-1,-6,-1,-1,6,1,6,6]
private theorem k936_5 : ClosedSkeleton12 w936_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_6 : List Int := [6,-1,-6,1,1,-6,-1,-1,6,1,6,6]
private theorem k936_6 : ClosedSkeleton12 w936_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w936_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w936_6 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w936_6 16 gates3 roots3) links3 = false
    have hp : readPairs w936_6 16 gates3 roots3 = [(code 26,code 20),(code 44,code 14),(code 7,code 12),(code 4,code 56),(code 32,code 40),(code 1,code 22),(code 48,code 56),(code 57,code 55),(code 1,code 3),(code 39,code 45),(code 50,code 7),(code 40,code 5),(code 34,code 45),(code 23,code 33),(code 40,code 27),(code 19,code 20),(code 46,code 1),(code 7,code 51)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w936_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w936_6 28 (by decide +kernel))
private def w936_7 : List Int := [6,-1,6,1,1,-6,-1,-1,6,1,6,6]
private theorem k936_7 : ClosedSkeleton12 w936_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_8 : List Int := [-1,-1,-1,6,1,-6,-1,-1,6,1,6,6]
private theorem k936_8 : ClosedSkeleton12 w936_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_9 : List Int := [1,1,1,6,1,-6,-1,-1,6,1,6,6]
private theorem k936_9 : ClosedSkeleton12 w936_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_10 : List Int := [-1,-1,6,1,-6,-6,-1,-1,6,1,6,6]
private theorem k936_10 : ClosedSkeleton12 w936_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w936_11 : List Int := [6,1,-6,-6,-6,-6,-1,-1,6,1,6,6]
private theorem k936_11 : ClosedSkeleton12 w936_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket936 : List (List Int) := [w936_0,w936_1,w936_2,w936_3,w936_4,w936_5,w936_6,w936_7,w936_8,w936_9,w936_10,w936_11]
private theorem cov936 : dfaShardWords suffix936 6 = bucket936 := by decide +kernel
theorem close936 (v : List Int) (hv : v ∈ dfaShardWords suffix936 6) : ClosedSkeleton12 v := by
  rw [cov936] at hv
  simp only [bucket936,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k936_0
  · exact hv.symm ▸ k936_1
  · exact hv.symm ▸ k936_2
  · exact hv.symm ▸ k936_3
  · exact hv.symm ▸ k936_4
  · exact hv.symm ▸ k936_5
  · exact hv.symm ▸ k936_6
  · exact hv.symm ▸ k936_7
  · exact hv.symm ▸ k936_8
  · exact hv.symm ▸ k936_9
  · exact hv.symm ▸ k936_10
  · exact hv.symm ▸ k936_11
#print axioms close936
end AK3.Cost13.Batch
