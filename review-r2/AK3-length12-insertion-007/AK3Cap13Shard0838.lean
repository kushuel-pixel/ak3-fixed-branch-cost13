import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix838 : List Int := [-6,-1,-1,-6,1,6]
private def w838_0 : List Int := [6,-1,-6,-1,-6,-1,-6,-1,-1,-6,1,6]
private theorem k838_0 : ClosedSkeleton12 w838_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_1 : List Int := [6,-1,6,-1,-6,-1,-6,-1,-1,-6,1,6]
private theorem k838_1 : ClosedSkeleton12 w838_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w838_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_1 10 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w838_1 16 gates3 roots3) links3 = false
    have hp : readPairs w838_1 16 gates3 roots3 = [(code 48,code 25),(code 37,code 49),(code 34,code 39),(code 27,code 5),(code 31,code 11),(code 39,code 36),(code 34,code 36),(code 6,code 9),(code 26,code 19),(code 12,code 51),(code 25,code 41),(code 19,code 31),(code 26,code 31),(code 28,code 29),(code 48,code 4),(code 3,code 22),(code 36,code 59),(code 4,code 25)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w838_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_1 28 (by decide +kernel))
private def w838_2 : List Int := [1,6,-1,-1,6,-1,-6,-1,-1,-6,1,6]
private theorem k838_2 : ClosedSkeleton12 w838_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w838_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w838_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_2 28 (by decide +kernel))
private def w838_3 : List Int := [-6,-6,1,6,6,-1,-6,-1,-1,-6,1,6]
private theorem k838_3 : ClosedSkeleton12 w838_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_4 : List Int := [6,-1,-1,-6,1,1,-6,-1,-1,-6,1,6]
private theorem k838_4 : ClosedSkeleton12 w838_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_5 : List Int := [-6,-1,-6,-1,-6,1,-6,-1,-1,-6,1,6]
private theorem k838_5 : ClosedSkeleton12 w838_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w838_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w838_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w838_5 28 (by decide +kernel))
private def w838_6 : List Int := [-1,6,1,1,-6,1,-6,-1,-1,-6,1,6]
private theorem k838_6 : ClosedSkeleton12 w838_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_7 : List Int := [1,6,1,1,6,1,-6,-1,-1,-6,1,6]
private theorem k838_7 : ClosedSkeleton12 w838_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_8 : List Int := [6,1,6,1,6,1,-6,-1,-1,-6,1,6]
private theorem k838_8 : ClosedSkeleton12 w838_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_9 : List Int := [-6,1,1,1,1,-6,-6,-1,-1,-6,1,6]
private theorem k838_9 : ClosedSkeleton12 w838_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w838_10 : List Int := [1,1,-6,1,1,-6,-6,-1,-1,-6,1,6]
private theorem k838_10 : ClosedSkeleton12 w838_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket838 : List (List Int) := [w838_0,w838_1,w838_2,w838_3,w838_4,w838_5,w838_6,w838_7,w838_8,w838_9,w838_10]
private theorem cov838 : dfaShardWords suffix838 6 = bucket838 := by decide +kernel
theorem close838 (v : List Int) (hv : v ∈ dfaShardWords suffix838 6) : ClosedSkeleton12 v := by
  rw [cov838] at hv
  simp only [bucket838,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k838_0
  · exact hv.symm ▸ k838_1
  · exact hv.symm ▸ k838_2
  · exact hv.symm ▸ k838_3
  · exact hv.symm ▸ k838_4
  · exact hv.symm ▸ k838_5
  · exact hv.symm ▸ k838_6
  · exact hv.symm ▸ k838_7
  · exact hv.symm ▸ k838_8
  · exact hv.symm ▸ k838_9
  · exact hv.symm ▸ k838_10
#print axioms close838
end AK3.Cost13.Batch
