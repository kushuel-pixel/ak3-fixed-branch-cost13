import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix82 : List Int := [-6,-1,-1,-1,-6,-1]
private def w82_0 : List Int := [1,1,6,6,-1,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_0 : ClosedSkeleton12 w82_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w82_0 4 gates3 roots3) links3 = false
    have hp : readPairs w82_0 4 gates3 roots3 = [(code 10,code 19),(code 8,code 49),(code 54,code 22),(code 45,code 43),(code 46,code 37),(code 41,code 3),(code 2,code 4),(code 53,code 9),(code 21,code 5),(code 20,code 30),(code 32,code 6),(code 59,code 27),(code 52,code 39),(code 47,code 29),(code 17,code 51),(code 56,code 13),(code 50,code 28),(code 11,code 12)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w82_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w82_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w82_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w82_0 28 (by decide +kernel))
private def w82_1 : List Int := [-6,1,6,-1,-6,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_1 : ClosedSkeleton12 w82_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_2 : List Int := [-6,1,6,1,-6,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_2 : ClosedSkeleton12 w82_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_3 : List Int := [6,1,-6,-1,6,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_3 : ClosedSkeleton12 w82_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_4 : List Int := [-1,-6,-6,-6,-6,1,-6,-1,-1,-1,-6,-1]
private theorem k82_4 : ClosedSkeleton12 w82_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_5 : List Int := [1,-6,-1,6,-1,-6,-6,-1,-1,-1,-6,-1]
private theorem k82_5 : ClosedSkeleton12 w82_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_6 : List Int := [1,-6,1,6,-1,-6,-6,-1,-1,-1,-6,-1]
private theorem k82_6 : ClosedSkeleton12 w82_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_7 : List Int := [-6,-1,-6,-6,1,-6,-6,-1,-1,-1,-6,-1]
private theorem k82_7 : ClosedSkeleton12 w82_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket82 : List (List Int) := [w82_0,w82_1,w82_2,w82_3,w82_4,w82_5,w82_6,w82_7]
private theorem cov82 : dfaShardWords suffix82 6 = bucket82 := by decide +kernel
theorem close82 (v : List Int) (hv : v ∈ dfaShardWords suffix82 6) : ClosedSkeleton12 v := by
  rw [cov82] at hv
  simp only [bucket82,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k82_0
  · exact hv.symm ▸ k82_1
  · exact hv.symm ▸ k82_2
  · exact hv.symm ▸ k82_3
  · exact hv.symm ▸ k82_4
  · exact hv.symm ▸ k82_5
  · exact hv.symm ▸ k82_6
  · exact hv.symm ▸ k82_7
#print axioms close82
end AK3.Cost13.Batch
