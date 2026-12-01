import AK3FirstGeneratorGrounding
import AK3ReadPos10
import AK3ReadNeg10

namespace AK3.LabelReplay.Grounding
open AK3.LabelReplay
set_option maxRecDepth 25000

theorem iter_add {A : Type*} (f : A → A) (m n : Nat) (x : A) :
    iter f (m+n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.succ_add]
    change f (iter f (m+n) x) = f (iter f m (iter f n x))
    rw [ih]

/-- Six of the ten-stage source words reuse the eight-stage images. -/
theorem ten_eq_eight_shift (p : Bool) (u i : Nat) (lo : 1≤i) (hi : i≤6) :
    iter (phi p u) 10 (gen i) = iter (phi p u) 8 (gen (i+2)) := by
  change iter (phi p u) (8+2) (gen i) = _
  rw [iter_add]
  have h : iter (phi p u) 2 (gen i) = gen (i+2) := by
    change phi p u (phi p u (gen i)) = _
    rw [phi_shift p u i lo (by omega), phi_shift p u (i+1) (by omega) (by omega)]
  rw [h]

theorem PosReuse0 : Pos10Route0Source = Pos8Route2Source := rfl
theorem PosReuse1 : Pos10Route1Source = Pos8Route3Source := rfl
theorem PosReuse2 : Pos10Route2Source = Pos8Route4Source := rfl
theorem PosReuse3 : Pos10Route3Source = Pos8Route5Source := rfl
theorem PosReuse4 : Pos10Route4Source = Pos8Route6Source := rfl
theorem PosReuse5 : Pos10Route5Source = Pos8Route7Source := rfl
theorem NegReuse0 : Neg10Route0Source = Neg8Route2Source := rfl
theorem NegReuse1 : Neg10Route1Source = Neg8Route3Source := rfl
theorem NegReuse2 : Neg10Route2Source = Neg8Route4Source := rfl
theorem NegReuse3 : Neg10Route3Source = Neg8Route5Source := rfl
theorem NegReuse4 : Neg10Route4Source = Neg8Route6Source := rfl
theorem NegReuse5 : Neg10Route5Source = Neg8Route7Source := rfl
#print axioms ten_eq_eight_shift
#print axioms PosReuse5
#print axioms NegReuse5
end AK3.LabelReplay.Grounding
