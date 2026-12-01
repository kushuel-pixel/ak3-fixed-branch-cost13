import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix401 : List Int := [6,1,-6,-6,-6,1]
private def w401_0 : List Int := [1,1,6,6,-1,-1,6,1,-6,-6,-6,1]
private theorem k401_0 : ClosedSkeleton12 w401_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w401_1 : List Int := [-6,1,6,-1,-6,-1,6,1,-6,-6,-6,1]
private theorem k401_1 : ClosedSkeleton12 w401_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w401_2 : List Int := [-6,1,6,1,-6,-1,6,1,-6,-6,-6,1]
private theorem k401_2 : ClosedSkeleton12 w401_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w401_3 : List Int := [6,1,-6,-1,6,-1,6,1,-6,-6,-6,1]
private theorem k401_3 : ClosedSkeleton12 w401_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w401_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w401_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w401_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w401_3 22 gates3 roots3) links3 = false
    have hp : readPairs w401_3 22 gates3 roots3 = [(code 41,code 33),(code 39,code 10),(code 42,code 14),(code 50,code 12),(code 40,code 26),(code 32,code 27),(code 59,code 14),(code 19,code 2),(code 18,code 55),(code 46,code 3),(code 7,code 48),(code 50,code 12),(code 11,code 55),(code 4,code 52),(code 16,code 33),(code 32,code 27),(code 1,code 34),(code 46,code 3)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w401_3 28 (by decide +kernel))
private def w401_4 : List Int := [-1,-6,-6,-6,-6,1,6,1,-6,-6,-6,1]
private theorem k401_4 : ClosedSkeleton12 w401_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w401_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w401_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w401_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w401_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w401_4 28 (by decide +kernel))
private def w401_5 : List Int := [1,6,1,-6,-1,6,6,1,-6,-6,-6,1]
private theorem k401_5 : ClosedSkeleton12 w401_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w401_6 : List Int := [6,-1,-6,-6,1,6,6,1,-6,-6,-6,1]
private theorem k401_6 : ClosedSkeleton12 w401_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w401_7 : List Int := [6,-1,6,6,1,6,6,1,-6,-6,-6,1]
private theorem k401_7 : ClosedSkeleton12 w401_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket401 : List (List Int) := [w401_0,w401_1,w401_2,w401_3,w401_4,w401_5,w401_6,w401_7]
private theorem cov401 : dfaShardWords suffix401 6 = bucket401 := by decide +kernel
theorem close401 (v : List Int) (hv : v ∈ dfaShardWords suffix401 6) : ClosedSkeleton12 v := by
  rw [cov401] at hv
  simp only [bucket401,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k401_0
  · exact hv.symm ▸ k401_1
  · exact hv.symm ▸ k401_2
  · exact hv.symm ▸ k401_3
  · exact hv.symm ▸ k401_4
  · exact hv.symm ▸ k401_5
  · exact hv.symm ▸ k401_6
  · exact hv.symm ▸ k401_7
#print axioms close401
end AK3.Cost13.Batch
