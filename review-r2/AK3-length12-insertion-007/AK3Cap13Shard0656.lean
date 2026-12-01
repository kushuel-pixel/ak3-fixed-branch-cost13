import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix656 : List Int := [6,6,-1,-1,-6,-6]
private def w656_0 : List Int := [-6,1,6,-1,-1,-1,6,6,-1,-1,-6,-6]
private theorem k656_0 : ClosedSkeleton12 w656_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_1 : List Int := [6,6,1,6,-1,-1,6,6,-1,-1,-6,-6]
private theorem k656_1 : ClosedSkeleton12 w656_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_2 : List Int := [-1,-6,-1,-6,-6,-1,6,6,-1,-1,-6,-6]
private theorem k656_2 : ClosedSkeleton12 w656_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_3 : List Int := [1,1,-6,-1,6,-1,6,6,-1,-1,-6,-6]
private theorem k656_3 : ClosedSkeleton12 w656_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_4 : List Int := [-6,1,6,1,1,1,6,6,-1,-1,-6,-6]
private theorem k656_4 : ClosedSkeleton12 w656_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_5 : List Int := [6,6,1,6,1,1,6,6,-1,-1,-6,-6]
private theorem k656_5 : ClosedSkeleton12 w656_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_6 : List Int := [-1,-6,-1,-6,-6,1,6,6,-1,-1,-6,-6]
private theorem k656_6 : ClosedSkeleton12 w656_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w656_6 4 gates3 roots3) links3 = false
    have hp : readPairs w656_6 4 gates3 roots3 = [(code 15,code 7),(code 21,code 21),(code 52,code 30),(code 12,code 22),(code 18,code 2),(code 41,code 29),(code 15,code 1),(code 17,code 17),(code 10,code 13),(code 3,code 5),(code 16,code 52),(code 59,code 49),(code 15,code 40),(code 54,code 54),(code 2,code 43),(code 27,code 51),(code 42,code 10),(code 11,code 9)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w656_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w656_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w656_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w656_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w656_7 : List Int := [1,1,-6,-1,6,1,6,6,-1,-1,-6,-6]
private theorem k656_7 : ClosedSkeleton12 w656_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_8 : List Int := [1,1,6,6,-1,6,6,6,-1,-1,-6,-6]
private theorem k656_8 : ClosedSkeleton12 w656_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_9 : List Int := [-1,6,6,1,1,6,6,6,-1,-1,-6,-6]
private theorem k656_9 : ClosedSkeleton12 w656_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_10 : List Int := [-6,-6,-6,-6,1,6,6,6,-1,-1,-6,-6]
private theorem k656_10 : ClosedSkeleton12 w656_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w656_11 : List Int := [6,1,-6,-1,6,6,6,6,-1,-1,-6,-6]
private theorem k656_11 : ClosedSkeleton12 w656_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket656 : List (List Int) := [w656_0,w656_1,w656_2,w656_3,w656_4,w656_5,w656_6,w656_7,w656_8,w656_9,w656_10,w656_11]
private theorem cov656 : dfaShardWords suffix656 6 = bucket656 := by decide +kernel
theorem close656 (v : List Int) (hv : v ∈ dfaShardWords suffix656 6) : ClosedSkeleton12 v := by
  rw [cov656] at hv
  simp only [bucket656,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k656_0
  · exact hv.symm ▸ k656_1
  · exact hv.symm ▸ k656_2
  · exact hv.symm ▸ k656_3
  · exact hv.symm ▸ k656_4
  · exact hv.symm ▸ k656_5
  · exact hv.symm ▸ k656_6
  · exact hv.symm ▸ k656_7
  · exact hv.symm ▸ k656_8
  · exact hv.symm ▸ k656_9
  · exact hv.symm ▸ k656_10
  · exact hv.symm ▸ k656_11
#print axioms close656
end AK3.Cost13.Batch
