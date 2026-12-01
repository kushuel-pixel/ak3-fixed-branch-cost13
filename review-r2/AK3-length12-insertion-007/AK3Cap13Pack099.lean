import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix399 : List Int := [1,1,-6,-6,-6,1]
private def w399_0 : List Int := [-1,-6,1,6,1,1,1,1,-6,-6,-6,1]
private theorem k399_0 : ClosedSkeleton12 w399_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_0 28 (by decide +kernel))
private def w399_1 : List Int := [-1,-1,-6,-6,-6,1,1,1,-6,-6,-6,1]
private theorem k399_1 : ClosedSkeleton12 w399_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_1 28 (by decide +kernel))
private def w399_2 : List Int := [1,6,6,-1,6,1,1,1,-6,-6,-6,1]
private theorem k399_2 : ClosedSkeleton12 w399_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_3 : List Int := [1,6,6,1,6,1,1,1,-6,-6,-6,1]
private theorem k399_3 : ClosedSkeleton12 w399_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_3 28 (by decide +kernel))
private def w399_4 : List Int := [-1,-1,6,6,6,1,1,1,-6,-6,-6,1]
private theorem k399_4 : ClosedSkeleton12 w399_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_4 28 (by decide +kernel))
private def w399_5 : List Int := [-1,6,-1,-1,-1,-6,1,1,-6,-6,-6,1]
private theorem k399_5 : ClosedSkeleton12 w399_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_6 : List Int := [-1,6,1,1,1,-6,1,1,-6,-6,-6,1]
private theorem k399_6 : ClosedSkeleton12 w399_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_7 : List Int := [-1,-6,-1,-1,-1,6,1,1,-6,-6,-6,1]
private theorem k399_7 : ClosedSkeleton12 w399_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_8 : List Int := [-1,-1,-1,-6,-1,6,1,1,-6,-6,-6,1]
private theorem k399_8 : ClosedSkeleton12 w399_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w399_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_8 28 (by decide +kernel))
private def w399_9 : List Int := [1,1,1,-6,-1,6,1,1,-6,-6,-6,1]
private theorem k399_9 : ClosedSkeleton12 w399_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_10 : List Int := [-1,-6,1,1,1,6,1,1,-6,-6,-6,1]
private theorem k399_10 : ClosedSkeleton12 w399_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w399_11 : List Int := [-6,-1,6,6,6,6,1,1,-6,-6,-6,1]
private theorem k399_11 : ClosedSkeleton12 w399_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w399_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w399_11 28 (by decide +kernel))
def bucket399 : List (List Int) := [w399_0,w399_1,w399_2,w399_3,w399_4,w399_5,w399_6,w399_7,w399_8,w399_9,w399_10,w399_11]
private theorem cov399 : dfaShardWords suffix399 6 = bucket399 := by decide +kernel
theorem close399 (v : List Int) (hv : v ∈ dfaShardWords suffix399 6) : ClosedSkeleton12 v := by
  rw [cov399] at hv
  simp only [bucket399,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k399_0
  · exact hv.symm ▸ k399_1
  · exact hv.symm ▸ k399_2
  · exact hv.symm ▸ k399_3
  · exact hv.symm ▸ k399_4
  · exact hv.symm ▸ k399_5
  · exact hv.symm ▸ k399_6
  · exact hv.symm ▸ k399_7
  · exact hv.symm ▸ k399_8
  · exact hv.symm ▸ k399_9
  · exact hv.symm ▸ k399_10
  · exact hv.symm ▸ k399_11
#print axioms close399
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix400 : List Int := [-6,1,-6,-6,-6,1]
private def w400_0 : List Int := [6,1,1,-6,-1,-1,-6,1,-6,-6,-6,1]
private theorem k400_0 : ClosedSkeleton12 w400_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w400_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w400_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w400_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_0 28 (by decide +kernel))
private def w400_1 : List Int := [6,1,1,6,-1,-1,-6,1,-6,-6,-6,1]
private theorem k400_1 : ClosedSkeleton12 w400_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w400_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w400_1 28 (by decide +kernel))
private def w400_2 : List Int := [1,6,-1,-1,-6,-1,-6,1,-6,-6,-6,1]
private theorem k400_2 : ClosedSkeleton12 w400_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_3 : List Int := [-6,1,-6,1,6,-1,-6,1,-6,-6,-6,1]
private theorem k400_3 : ClosedSkeleton12 w400_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_4 : List Int := [-6,-6,-1,-6,-6,1,-6,1,-6,-6,-6,1]
private theorem k400_4 : ClosedSkeleton12 w400_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_5 : List Int := [-6,-6,-1,6,6,1,-6,1,-6,-6,-6,1]
private theorem k400_5 : ClosedSkeleton12 w400_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w400_6 : List Int := [1,1,-6,-1,-1,-6,-6,1,-6,-6,-6,1]
private theorem k400_6 : ClosedSkeleton12 w400_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket400 : List (List Int) := [w400_0,w400_1,w400_2,w400_3,w400_4,w400_5,w400_6]
private theorem cov400 : dfaShardWords suffix400 6 = bucket400 := by decide +kernel
theorem close400 (v : List Int) (hv : v ∈ dfaShardWords suffix400 6) : ClosedSkeleton12 v := by
  rw [cov400] at hv
  simp only [bucket400,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k400_0
  · exact hv.symm ▸ k400_1
  · exact hv.symm ▸ k400_2
  · exact hv.symm ▸ k400_3
  · exact hv.symm ▸ k400_4
  · exact hv.symm ▸ k400_5
  · exact hv.symm ▸ k400_6
#print axioms close400
end AK3.Cost13.Batch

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

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix402 : List Int := [-1,-6,-6,-6,-6,1]
private def w402_0 : List Int := [6,1,6,-1,-1,-1,-1,-6,-6,-6,-6,1]
private theorem k402_0 : ClosedSkeleton12 w402_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_1 : List Int := [-1,6,-1,-6,-6,-1,-1,-6,-6,-6,-6,1]
private theorem k402_1 : ClosedSkeleton12 w402_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_2 : List Int := [1,1,6,-1,6,-1,-1,-6,-6,-6,-6,1]
private theorem k402_2 : ClosedSkeleton12 w402_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_3 : List Int := [-6,-1,-1,-6,1,-6,-1,-6,-6,-6,-6,1]
private theorem k402_3 : ClosedSkeleton12 w402_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_4 : List Int := [6,-1,-6,-1,-6,-6,-1,-6,-6,-6,-6,1]
private theorem k402_4 : ClosedSkeleton12 w402_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_5 : List Int := [6,-1,6,-1,-6,-6,-1,-6,-6,-6,-6,1]
private theorem k402_5 : ClosedSkeleton12 w402_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_6 : List Int := [6,1,1,-6,-1,6,-1,-6,-6,-6,-6,1]
private theorem k402_6 : ClosedSkeleton12 w402_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w402_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w402_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w402_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w402_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w402_6 28 (by decide +kernel))
private def w402_7 : List Int := [6,1,1,6,-1,6,-1,-6,-6,-6,-6,1]
private theorem k402_7 : ClosedSkeleton12 w402_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_8 : List Int := [6,6,6,6,1,6,-1,-6,-6,-6,-6,1]
private theorem k402_8 : ClosedSkeleton12 w402_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w402_9 : List Int := [-6,1,-6,1,6,6,-1,-6,-6,-6,-6,1]
private theorem k402_9 : ClosedSkeleton12 w402_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket402 : List (List Int) := [w402_0,w402_1,w402_2,w402_3,w402_4,w402_5,w402_6,w402_7,w402_8,w402_9]
private theorem cov402 : dfaShardWords suffix402 6 = bucket402 := by decide +kernel
theorem close402 (v : List Int) (hv : v ∈ dfaShardWords suffix402 6) : ClosedSkeleton12 v := by
  rw [cov402] at hv
  simp only [bucket402,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k402_0
  · exact hv.symm ▸ k402_1
  · exact hv.symm ▸ k402_2
  · exact hv.symm ▸ k402_3
  · exact hv.symm ▸ k402_4
  · exact hv.symm ▸ k402_5
  · exact hv.symm ▸ k402_6
  · exact hv.symm ▸ k402_7
  · exact hv.symm ▸ k402_8
  · exact hv.symm ▸ k402_9
#print axioms close402
end AK3.Cost13.Batch
