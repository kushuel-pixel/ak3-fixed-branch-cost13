import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix846 : List Int := [1,1,1,-6,1,6]
private def w846_0 : List Int := [-6,1,-6,-6,1,1,1,1,1,-6,1,6]
private theorem k846_0 : ClosedSkeleton12 w846_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_1 : List Int := [-1,-6,-1,6,1,1,1,1,1,-6,1,6]
private theorem k846_1 : ClosedSkeleton12 w846_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w846_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w846_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_1 28 (by decide +kernel))
private def w846_2 : List Int := [-6,-1,-1,-6,-6,1,1,1,1,-6,1,6]
private theorem k846_2 : ClosedSkeleton12 w846_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_3 : List Int := [6,6,-1,-1,6,1,1,1,1,-6,1,6]
private theorem k846_3 : ClosedSkeleton12 w846_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_4 : List Int := [-1,6,6,-1,6,1,1,1,1,-6,1,6]
private theorem k846_4 : ClosedSkeleton12 w846_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_5 : List Int := [-6,-6,1,-6,-1,-6,1,1,1,-6,1,6]
private theorem k846_5 : ClosedSkeleton12 w846_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_6 : List Int := [6,1,-6,1,1,-6,1,1,1,-6,1,6]
private theorem k846_6 : ClosedSkeleton12 w846_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_7 : List Int := [1,1,-6,-1,-6,-6,1,1,1,-6,1,6]
private theorem k846_7 : ClosedSkeleton12 w846_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w846_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w846_7 28 (by decide +kernel))
private def w846_8 : List Int := [-1,-1,-1,-6,1,6,1,1,1,-6,1,6]
private theorem k846_8 : ClosedSkeleton12 w846_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w846_8 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w846_8 10 gates3 roots3) links3 = false
    have hp : readPairs w846_8 10 gates3 roots3 = [(code 8,code 28),(code 33,code 51),(code 22,code 26),(code 25,code 12),(code 11,code 31),(code 50,code 53),(code 53,code 37),(code 14,code 22),(code 5,code 48),(code 36,code 3),(code 41,code 25),(code 46,code 47),(code 47,code 6),(code 55,code 5),(code 51,code 34),(code 31,code 27),(code 59,code 36),(code 32,code 8)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w846_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w846_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w846_8 28 (by decide +kernel))
private def w846_9 : List Int := [1,1,1,-6,1,6,1,1,1,-6,1,6]
private theorem k846_9 : ClosedSkeleton12 w846_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w846_10 : List Int := [-6,1,6,6,6,6,1,1,1,-6,1,6]
private theorem k846_10 : ClosedSkeleton12 w846_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket846 : List (List Int) := [w846_0,w846_1,w846_2,w846_3,w846_4,w846_5,w846_6,w846_7,w846_8,w846_9,w846_10]
private theorem cov846 : dfaShardWords suffix846 6 = bucket846 := by decide +kernel
theorem close846 (v : List Int) (hv : v ∈ dfaShardWords suffix846 6) : ClosedSkeleton12 v := by
  rw [cov846] at hv
  simp only [bucket846,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k846_0
  · exact hv.symm ▸ k846_1
  · exact hv.symm ▸ k846_2
  · exact hv.symm ▸ k846_3
  · exact hv.symm ▸ k846_4
  · exact hv.symm ▸ k846_5
  · exact hv.symm ▸ k846_6
  · exact hv.symm ▸ k846_7
  · exact hv.symm ▸ k846_8
  · exact hv.symm ▸ k846_9
  · exact hv.symm ▸ k846_10
#print axioms close846
end AK3.Cost13.Batch
